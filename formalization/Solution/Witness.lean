module

public import Solution.FlatWall

/-! Definition 2.1, expressed in the same preferred chart and product connection as the frozen Certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] (B : Body d X)

/-- The null-tangent test (2.2). The unit sphere is the one of the supplied metric. -/
def TangentTest (S : ℝ × X → ℝ) (z : ℝ × X) : Prop :=
  let y := chartAt (Vec d) z.2 z.2
  let T := localField z.2 S
  ∃ v : Vec d, (∑ i, ∑ j, metric B z.2 y i j * v i * v j) = 1 ∧
    fderiv ℝ T (z.1,y) (1,v) = 0 ∧ hess B z.2 T (z.1,y) (1,v) (1,v) ≤ 0

/-- A witness is nonempty at the middle. Only interior times have to pass
the test, which is conditional on a nonzero differential and, at the
specified unmeasured wall, a negative outward derivative. -/
structure Witness (b : ℝ) (H E F : Set (ℝ × X)) : Prop where
  closed : IsClosed F
  hidden : F ⊆ H
  middle : ∃ z ∈ F, z.1 = 0
  test : ∀ z ∈ F, z.1 ∈ Ioo (-b) b → ∀ S : ℝ × X → ℝ,
    let T := localField z.2 S
    let a := (z.1,chartAt (Vec d) z.2 z.2)
    ContDiffAt ℝ 2 T a → IsLocalMaxOn S F z → fderiv ℝ T a ≠ 0 →
    (z ∈ E → OutNegative B S z.1 z.2) → TangentTest B S z

variable {B} {H E F : Set (ℝ × X)} {b : ℝ}

theorem Witness.mono {H' E' : Set (ℝ × X)} (hw : Witness B b H E F)
    (hh : F ⊆ H') (he : F ∩ E ⊆ E') : Witness B b H' E' F := by
  refine ⟨hw.closed,hh,hw.middle,?_⟩
  intro z hz ht S
  dsimp only
  intro hd hm hn ho
  exact hw.test z hz ht S hd hm hn (fun h ↦ ho (he ⟨hz,h⟩))

theorem Witness.restrict {a : ℝ} (hw : Witness B b H E F) (ha : 0 ≤ a) (hab : a ≤ b) :
    Witness B a (H ∩ (J a ×ˢ univ)) (E ∩ (J a ×ˢ univ)) (F ∩ (J a ×ˢ univ)) := by
  refine ⟨hw.closed.inter (isClosed_Icc.prod isClosed_univ), inter_subset_inter_left _ hw.hidden,
    ?_,?_⟩
  · obtain ⟨z,hz,h0⟩ := hw.middle
    exact ⟨z,⟨hz,⟨by rw [h0]; exact ⟨neg_nonpos.mpr ha,ha⟩,mem_univ _⟩⟩,h0⟩
  · intro z hz ht S
    dsimp only
    intro hd hm hn ho
    have ht' : z.1 ∈ Ioo (-b) b := ⟨(neg_le_neg hab).trans_lt ht.1,ht.2.trans_le hab⟩
    have hu : J a ×ˢ (univ : Set X) ∈ 𝓝 z :=
      prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
    have hm' : IsLocalMaxOn S F z := by
      unfold IsLocalMaxOn at *
      rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hu)] at hm
    exact hw.test z hz.1 ht' S hd hm' hn (fun h ↦ ho ⟨h,hz.2⟩)

section Local
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → ℝ} {A : Set Y} {z v : Y}

omit [NormedSpace ℝ Y] in
theorem along_max {ι : Type*} {l : Filter ι} {c : ι → Y} (hm : IsLocalMaxOn f A z)
    (hc : Tendsto c l (𝓝 z)) (hA : ∀ᶠ t in l, c t ∈ A) :
    ∀ᶠ t in l, f (c t) ≤ f z :=
  ((tendsto_nhdsWithin_iff.mpr ⟨hc,hA⟩).eventually hm)

theorem one_sided_max (hm : IsLocalMaxOn f A z) (hf : ContDiffAt ℝ 2 f z)
    (hA : ∀ᶠ s in 𝓝[>] (0:ℝ), z + s • v ∈ A) :
    fderiv ℝ f z v ≤ 0 ∧ (fderiv ℝ f z v = 0 →
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v ≤ 0) := by
  have hm' := along_max hm (ray_tendsto z v) hA
  constructor
  · by_contra! hp
    obtain ⟨s,hs,hs'⟩ := (hm'.and (ray_increases (hf.differentiableAt (by norm_num)) hp)).exists
    exact hs'.not_ge hs
  · intro he
    by_contra! hp
    let c := fun s : ℝ ↦ z + s • v
    have hc : c 0 = z := by simp [c]
    have hd (s : ℝ) : HasDerivAt c v s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add z
    have hd2 := curve_deriv (f := f) (c := c) (by rwa [hc]) (.of_forall hd)
      (hasDerivAt_const (0:ℝ) v)
    rw [hc,map_zero,add_zero] at hd2
    have ht : deriv (f ∘ c) 0 = 0 := by
      have hf0 : ContDiffAt ℝ 2 f (c 0) := by rwa [hc]
      rw [((hf0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)).deriv,hc,he]
    have hs := hf.eventually (by simp)
    have hD : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (f ∘ c) (deriv (f ∘ c) t) t := by
      have hc' : Tendsto c (𝓝 0) (𝓝 z) := hc ▸ (hd 0).continuousAt.tendsto
      filter_upwards [hc'.eventually hs] with t ht'
      exact ((ht'.differentiableAt (by norm_num)).comp t (hd t).differentiableAt).hasDerivAt
    obtain ⟨s,h1,h2⟩ := (hm'.and (rises_right hD hd2 hp ht.ge)).exists
    exact h2.not_ge (by simp only [Function.comp_apply,hc]; exact h1)

theorem line_max (hm : IsLocalMaxOn f A z) (hf : ContDiffAt ℝ 2 f z)
    (hA : ∀ᶠ s in 𝓝 (0:ℝ), z + s • v ∈ A) :
    fderiv ℝ f z v = 0 ∧ fderiv ℝ (fun y ↦ fderiv ℝ f y v) z v ≤ 0 := by
  have h1 := one_sided_max hm hf (hA.filter_mono nhdsWithin_le_nhds)
  have h2 : ∀ᶠ s in 𝓝 (0:ℝ), z + s • (-v) ∈ A := by
    have he : Tendsto (fun s : ℝ ↦ -s) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    simpa only [neg_smul,smul_neg] using he.eventually hA
  have h3 := (one_sided_max hm hf (h2.filter_mono nhdsWithin_le_nhds)).1
  rw [map_neg] at h3
  have hz := le_antisymm h1.1 (neg_nonpos.mp h3)
  exact ⟨hz,h1.2 hz⟩
end Local

section Flat
variable {Ω : Set (Vec d)} {S : ℝ × Vec d → ℝ}
    {A H E : Set (ℝ × Vec d)} {z : ℝ × Vec d}

theorem tangentTest_flat :
    TangentTest (flat Ω) S z ↔ ∃ v : Vec d, ‖v‖ = 1 ∧
      fderiv ℝ S z (1,v) = 0 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ S y (1,v)) z (1,v) ≤ 0 := by
  have hunit (v : Vec d) : ‖v‖^2 = 1 ↔ ‖v‖ = 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg v]
    · intro h; rw [h,one_pow]
  simp only [TangentTest,flat_speed,hunit,flat_hess]
  rfl

theorem tangentTest_of_line (hm : IsLocalMaxOn S A z) (hf : ContDiffAt ℝ 2 S z)
    {v : Vec d} (hv : ‖v‖ = 1)
    (hA : ∀ᶠ s in 𝓝 (0:ℝ), z + s • ((1:ℝ),v) ∈ A) : TangentTest (flat Ω) S z :=
  tangentTest_flat.mpr ⟨v,hv,line_max hm hf hA⟩

theorem witness_flat (hc : IsClosed A) (hs : A ⊆ H) (h0 : ∃ z ∈ A, z.1 = 0)
    (ht : ∀ z ∈ A, z.1 ∈ Ioo (-b) b → ∀ S : ℝ × Vec d → ℝ,
      ContDiffAt ℝ 2 S z → IsLocalMaxOn S A z → fderiv ℝ S z ≠ 0 →
      (z ∈ E → OutNegative (flat Ω) S z.1 z.2) → TangentTest (flat Ω) S z) :
    Witness (flat Ω) b H E A := ⟨hc,hs,h0,ht⟩
end Flat

end RobustWave
