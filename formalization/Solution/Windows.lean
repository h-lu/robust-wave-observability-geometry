module

public import Solution.Alternative
public import Solution.ExposedAvoid
public import Solution.Threshold

/-! The stationary and moving compact pairs, with the time faces retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Relative
variable {A : Type*} [TopologicalSpace A] {Y V U K Z : Set A}

theorem RelOpen.subset (h : RelOpen Y U) : U ⊆ Y := by
  obtain ⟨V,_,rfl⟩ := h
  exact inter_subset_left

theorem RelOpen.outside (h : RelOpen Y U) (hk : IsCompact K) (hs : K ⊆ Y) : IsCompact (K \ U) := by
  obtain ⟨V,hV,rfl⟩ := h
  rw [show K \ (Y ∩ V) = K \ V from Set.ext fun x ↦
    ⟨fun hx ↦ ⟨hx.1,fun h ↦ hx.2 ⟨hs hx.1,h⟩⟩, fun hx ↦ ⟨hx.1,fun h ↦ hx.2 h.2⟩⟩]
  exact hk.diff hV

theorem RelOpen.rebase (h : RelOpen (V ∩ Y) U) (ho : IsOpen V) : RelOpen Y U := by
  obtain ⟨W,hW,rfl⟩ := h
  exact ⟨V ∩ W,ho.inter hW,by rw [inter_comm V Y,inter_assoc]⟩

theorem RelOpen.shrink [T2Space A] [LocallyCompactSpace A]
    (h : RelOpen Y U) (hy : IsClosed Y) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ U₀, Margin Y U U₀ ∧ K ⊆ U₀ := by
  obtain ⟨V,ho,rfl⟩ := h
  obtain ⟨W,hw,hk',hc,hc'⟩ := exists_open_between_and_isCompact_closure hk ho
    (hs.trans inter_subset_right)
  have hu : closure (Y ∩ W) ⊆ Y ∩ closure W :=
    subset_inter (closure_minimal inter_subset_left hy) (closure_mono inter_subset_right)
  refine ⟨Y ∩ W,⟨⟨W,hw,rfl⟩,?_,hu.trans (inter_subset_inter Subset.rfl hc)⟩,
    subset_inter (hs.trans inter_subset_left) hk'⟩
  exact hc'.of_isClosed_subset isClosed_closure (hu.trans inter_subset_right)

theorem RelOpen.shrink_on [T2Space A] [LocallyCompactSpace A]
    (h : RelOpen (V ∩ Y) U) (ho : IsOpen V) (hy : IsClosed Y)
    (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ U₀, Margin (V ∩ Y) U U₀ ∧ K ⊆ U₀ := by
  obtain ⟨U₀,⟨⟨W,hw,he⟩,hc,hh⟩,hsub⟩ := (h.rebase ho).shrink hy hk hs
  have hU : U₀ ⊆ V := (subset_closure.trans hh).trans (h.subset.trans inter_subset_left)
  refine ⟨U₀,⟨⟨W,hw,?_⟩,hc,hh⟩,hsub⟩
  rw [inter_assoc,← he,inter_eq_self_of_subset_right hU]
end Relative
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable {U K : Set X}

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.frontier_sub (hB : Admissible B) : frontier B.D ⊆ B.D :=
  frontier_subset_closure.trans hB.2.1.isClosed.closure_subset

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem stationary_pair (hB : Admissible B) (hU : RelOpen B.D U) :
    PairData B b (J b ×ˢ (B.D \ U)) (J b ×ˢ ((B.D \ U) ∩ frontier B.D)) := by
  have hk := hU.outside hB.2.1 (Subset.rfl)
  exact ⟨hB,isCompact_Icc.prod hk,prod_mono_right sdiff_subset,
    isCompact_Icc.prod (hk.inter_right isClosed_frontier),prod_mono_right inter_subset_left,
    fun _ h ↦ h.2.2⟩

theorem open_slab {Y : Type*} (b : ℝ) (K : Set Y) :
    Ioo (-b) b ×ˢ K = (Ioo (-b) b ×ˢ (univ : Set Y)) ∩ (J b ×ˢ K) := by
  ext z
  exact ⟨fun h ↦ ⟨⟨h.1,mem_univ _⟩,⟨Ioo_subset_Icc_self h.1,h.2⟩⟩,fun h ↦ ⟨h.1.1,h.2.2⟩⟩

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem volume_open_closed (hw : RelOpen (volumeBase B b) W) : RelOpen (J b ×ˢ B.D) W := by
  rw [volumeBase,open_slab] at hw
  exact hw.rebase (isOpen_Ioo.prod isOpen_univ)

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem wall_open_closed (hg : RelOpen (wallBase B b) G) : RelOpen (J b ×ˢ frontier B.D) G := by
  rw [wallBase,open_slab] at hg
  exact hg.rebase (isOpen_Ioo.prod isOpen_univ)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem moving_pair (hB : Admissible B) (hw : RelOpen (volumeBase B b) W)
    (hg : RelOpen (wallBase B b) G) :
    PairData B b ((J b ×ˢ B.D) \ W)
      ((((J b ×ˢ B.D) \ W) ∩ (J b ×ˢ frontier B.D)) \ G) := by
  have hc := (volume_open_closed hw).outside (isCompact_Icc.prod hB.2.1) Subset.rfl
  exact ⟨hB,hc,sdiff_subset,(wall_open_closed hg).outside
    (hc.inter_right (isClosed_Icc.prod isClosed_frontier)) inter_subset_right,
    sdiff_subset.trans inter_subset_left,fun _ h ↦ h.1.2.2⟩

theorem static_failure_iff (hB : Admissible B) (hU : RelOpen B.D U) :
    ¬ Static B b U ↔ ∃ F, Witness B b (J b ×ˢ (B.D \ U))
      (J b ×ˢ ((B.D \ U) ∩ frontier B.D)) F :=
  (stationary_pair hB hU).failure_iff

/-- The observation sets themselves, before shrinking, miss this compact
witness. This uses the extra alternative only on G. -/
theorem moving_failure_iff (hB : Admissible B) (hw : RelOpen (volumeBase B b) W)
    (hg : RelOpen (wallBase B b) G)
    (ha : ∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2) :
    ¬ Moving B b W G ↔
      ∃ F, Witness B b ((J b ×ˢ B.D) \ W)
        ((((J b ×ˢ B.D) \ W) ∩ (J b ×ˢ frontier B.D)) \ G) F ∧
        IsCompact F ∧ Disjoint F (W ∪ G) := by
  have D := moving_pair hB hw hg
  rw [Moving,D.failure_iff]
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,hF,D.compact.of_isClosed_subset hF.closed hF.hidden,?_⟩
    have hG := hF.avoids_measured hB D.inside hg ha
    exact disjoint_left.mpr fun _ h hh ↦ hh.elim (hF.hidden h).2 (disjoint_left.mp hG h)
  · rintro ⟨F,hF,_⟩
    exact ⟨F,hF⟩

theorem Static.longer (h : Static B b U) (hB : Admissible B) (hU : RelOpen B.D U)
    {c : ℝ} (hb : 0 ≤ b) (hc : b ≤ c) : Static B c U := by
  by_contra hn
  obtain ⟨F,hF⟩ := (static_failure_iff hB hU).mp hn
  have hr := hF.restrict hb hc
  apply (static_failure_iff hB hU).mpr _ h
  exact ⟨_,hr.mono (fun z hz ↦ ⟨hz.2.1,(hF.hidden hz.1).2⟩)
    (fun z hz ↦ ⟨hz.1.2.1,hz.2.1.2⟩)⟩

end RobustWave
