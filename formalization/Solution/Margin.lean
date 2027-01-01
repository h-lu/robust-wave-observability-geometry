module

public import Solution.Windows

/-! Shrink the observations once while preserving every strict inequality of the same certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable {U K : Set X}

/-- The value and Hessian constraints, written as implications on the whole slab. -/
def bulkSigns (B : Body d X) (b : ℝ) (f : ℝ × X → ℝ) :=
  {z | Lit B f z ∧ (z.1 = 0 → 0 < f z) ∧ (z.1 = -b ∨ z.1 = b → f z < 0)}

def wallSigns (B : Body d X) (f : ℝ × X → ℝ) :=
  {z | z.2 ∈ frontier B.D → Inward B f z}

def volumeDefect (B : Body d X) (b : ℝ) (f : ℝ × X → ℝ) :=
  (J b ×ˢ B.D) \ interior (bulkSigns B b f)

def wallDefect (B : Body d X) (b : ℝ) (f : ℝ × X → ℝ) :=
  (J b ×ˢ frontier B.D) \ interior (wallSigns B f)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Admissible.volumeDefect_compact (hB : Admissible B) (b : ℝ) (f : ℝ × X → ℝ) :
    IsCompact (volumeDefect B b f) :=
  (isCompact_Icc.prod hB.2.1).diff isOpen_interior

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.wallDefect_compact (hB : Admissible B) (b : ℝ) (f : ℝ × X → ℝ) :
    IsCompact (wallDefect B b f) :=
  (isCompact_Icc.prod (hB.2.1.of_isClosed_subset isClosed_frontier hB.frontier_sub)).diff
    isOpen_interior

omit [T2Space X] in
theorem Smooth.bulk_interior (hf : Smooth B b f) (hB : Admissible B)
    (hz : z ∈ J b ×ˢ B.D) (hs : z ∈ bulkSigns B b f) :
    z ∈ interior (bulkSigns B b f) := by
  have hc := (hf.regular hz).continuousAt
  have hm : ∀ᶠ x in 𝓝 z, x.1 = 0 → 0 < f x := by
    by_cases h : z.1 = 0
    · exact (hc.eventually (lt_mem_nhds (hs.2.1 h))).mono fun _ h _ ↦ h
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds h)] with x hx
    exact fun h ↦ False.elim (hx h)
  have he : ∀ᶠ x in 𝓝 z, x.1 = -b ∨ x.1 = b → f x < 0 := by
    by_cases h : z.1 = -b ∨ z.1 = b
    · exact (hc.eventually (gt_mem_nhds (hs.2.2 h))).mono fun _ h _ ↦ h
    have h1 : z.1 ≠ -b := fun he ↦ h (.inl he)
    have h2 : z.1 ≠ b := fun he ↦ h (.inr he)
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds h1),
      continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds h2)] with x hx hx'
    exact fun h ↦ False.elim (h.elim hx hx')
  exact mem_interior_iff_mem_nhds.mpr
    ((hs.1.near hB ((hf.preferred hz).of_le (by simp))).and (hm.and he))

omit [T2Space X] in
theorem Smooth.wall_interior (hf : Smooth B b f) (hB : Admissible B)
    (hz : z ∈ J b ×ˢ B.D) (hw : z.2 ∈ frontier B.D) (ho : OutNegative B f z.1 z.2) :
    z ∈ interior (wallSigns B f) :=
  mem_interior_iff_mem_nhds.mpr (ho.near hB hw ((hf.preferred hz).of_le (by simp)))

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Smooth.certificate_of_cover (hf : Smooth B b f)
    (hh : H ⊆ J b ×ˢ B.D) (hE : E ⊆ J b ×ˢ frontier B.D)
    (hv : Disjoint H (volumeDefect B b f)) (hw : Disjoint E (wallDefect B b f)) :
    Certificate B b H E := by
  have hu : H ⊆ bulkSigns B b f := fun z hz ↦ interior_subset
    (Classical.byContradiction fun h ↦ disjoint_left.mp hv hz ⟨hh hz,h⟩)
  have hg : E ⊆ wallSigns B f := fun z hz ↦ interior_subset
    (Classical.byContradiction fun h ↦ disjoint_left.mp hw hz ⟨hE hz,h⟩)
  exact ⟨_,hf,fun z hz ↦ (lit_iff _ _ _).mp (hu hz).1,
    fun z hz ↦ hg hz (hE hz).2,fun z hz ↦ (hu hz).2.1,fun z hz ↦ (hu hz).2.2⟩

theorem Static.fixed_margin (hs : Static B b U) (hB : Admissible B) (hU : RelOpen B.D U) :
    ∃ U₀, Margin B.D U U₀ ∧ Static B b U₀ := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨f,hf,hl,ho,hm,he⟩ := hs
  let A := volumeDefect B b f ∪ wallDefect B b f
  have hc : IsCompact (Prod.snd '' A) :=
    ((hB.volumeDefect_compact b f).union (hB.wallDefect_compact b f)).image continuous_snd
  have hu : Prod.snd '' A ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    by_contra h
    rcases hz with hv | hw
    · have hk : z ∈ J b ×ˢ (B.D \ U) := ⟨hv.1.1,hv.1.2,h⟩
      exact hv.2 (hf.bulk_interior hB hv.1
        ⟨(lit_iff _ _ _).mpr (hl _ hk),hm z hk,he z hk⟩)
    · have hx := hB.frontier_sub hw.1.2
      exact hw.2 (hf.wall_interior hB ⟨hw.1.1,hx⟩ hw.1.2 (ho z ⟨hw.1.1,⟨hx,h⟩,hw.1.2⟩))
  obtain ⟨U₀,hM,ha⟩ := hU.shrink hB.2.1.isClosed hc hu
  exact ⟨U₀,hM,hf.certificate_of_cover (prod_mono_right sdiff_subset)
    (prod_mono_right inter_subset_right)
    (disjoint_left.mpr fun z hz h ↦ hz.2.2 (ha ⟨z,.inl h,rfl⟩))
    (disjoint_left.mpr fun z hz h ↦ hz.2.1.2 (ha ⟨z,.inr h,rfl⟩))⟩

omit [IsManifold (Iₑ d) ∞ X] [MeasurableSpace X] in
theorem slab_shrink [LocallyCompactSpace X] (hK : IsClosed K) (h : RelOpen (Ioo (-b) b ×ˢ K) W)
    (hc : IsCompact H) (hs : H ⊆ W) :
    ∃ W₀, Margin (Ioo (-b) b ×ˢ K) W W₀ ∧ H ⊆ W₀ := by
  rw [open_slab] at h ⊢
  exact h.shrink_on (isOpen_Ioo.prod isOpen_univ) (isClosed_Icc.prod hK) hc hs

/-- First cover the wall defects outside W, then cover the remaining wall
defects and all bulk defects by a single volume subwindow. -/
theorem Moving.fixed_margin (hs : Moving B b W G) (hB : Admissible B)
    (hw : RelOpen (volumeBase B b) W) (hg : RelOpen (wallBase B b) G) :
    ∃ W₀ G₀, Margin (volumeBase B b) W W₀ ∧ Margin (wallBase B b) G G₀ ∧
      Moving B b W₀ G₀ := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨f,hf,hl,ho,hm,he⟩ := hs
  have hv : volumeDefect B b f ⊆ W := by
    intro z hz
    by_contra h
    have hk : z ∈ (J b ×ˢ B.D) \ W := ⟨hz.1,h⟩
    exact hz.2 (hf.bulk_interior hB hz.1
      ⟨(lit_iff _ _ _).mpr (hl z hk),hm z hk,he z hk⟩)
  have hwall : wallDefect B b f ⊆ J b ×ˢ B.D :=
    fun _ hz ↦ ⟨hz.1.1,hB.frontier_sub hz.1.2⟩
  have hgw : wallDefect B b f \ W ⊆ G := by
    intro z hz
    by_contra h
    have hk := hwall hz.1
    exact hz.1.2 (hf.wall_interior hB hk hz.1.1.2 (ho z ⟨⟨⟨hk,hz.2⟩,hz.1.1⟩,h⟩))
  have hc := hB.wallDefect_compact b f
  obtain ⟨G₀,hG₀,hG⟩ := slab_shrink isClosed_frontier hg
    ((volume_open_closed hw).outside hc hwall) hgw
  have hvw : wallDefect B b f \ G₀ ⊆ W := by
    intro z hz
    exact Classical.byContradiction fun h ↦ hz.2 (hG ⟨hz.1,h⟩)
  have hc' := (wall_open_closed (G := G₀) (B := B) hG₀.1).outside hc sdiff_subset
  obtain ⟨W₀,hW₀,hW⟩ := slab_shrink hB.2.1.isClosed hw
    ((hB.volumeDefect_compact b f).union hc') (union_subset hv hvw)
  refine ⟨W₀,G₀,hW₀,hG₀,hf.certificate_of_cover sdiff_subset
    (sdiff_subset.trans inter_subset_right) ?_ ?_⟩
  · exact disjoint_left.mpr fun _ h h' ↦ h.2 (hW (.inl h'))
  · exact disjoint_left.mpr fun _ h h' ↦ h.1.1.2 (hW (.inr ⟨h',h.2⟩))

end RobustWave
