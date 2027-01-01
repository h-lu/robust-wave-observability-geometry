module

public import Solution.UniformCoefficients

/-! Small-volume estimate by translations of an event in the finite coefficient cube. Counting the dimension of the available shifts suffices. No determinant formula is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {r s a b M R L : ℝ} {A : Finset E}
open Real
variable {I J : Type*} {D : Set (I → ℝ)}

theorem translated [Fintype I] (hD : MeasurableSet D) (hsub : D ⊆ cube I)
    (A : Finset E) (σ : E → I → ℝ) (hr : 0 < r) (hk : (Fintype.card I:ℝ)*r ≤ 1)
    (hb : ∀ x ∈ A, ∀ i, |σ x i| ≤ r)
    (hd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ u ∈ D, ∀ v ∈ D, u - v ≠ σ x - σ y) :
    (A.card:ℝ) * (volume : Measure (I → ℝ)).real D ≤ exp 2 := by
  let μ : Measure (I → ℝ) := volume
  let V := fun x ↦ (fun u ↦ u + σ x) ⁻¹' D
  let L := Icc (fun _ : I ↦ -r) (fun _ ↦ 1+r)
  have hS (x : E) (hx : x ∈ A) : V x ⊆ L := by
    intro u hu
    have he := in_cube.mp (hsub (show u + σ x ∈ D from hu))
    constructor
    · intro i
      have hh : 0 ≤ u i + σ x i := (he i).1
      linarith [(abs_le.mp (hb x hx i)).2]
    · intro i
      have hh : u i + σ x i ≤ 1 := (he i).2
      linarith [(abs_le.mp (hb x hx i)).1]
  have hdis : (A : Set E).PairwiseDisjoint V := by
    intro x hx y hy hxy
    exact disjoint_left.mpr fun u hu hv ↦
      hd x hx y hy hxy (u + σ x) hu (u + σ y) hv (by abel)
  have hh : μ L ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hle := (measureReal_mono (iUnion₂_subset hS) hh).trans (enlarge hr hk)
  rw [measureReal_biUnion_finset hdis (fun _ _ ↦ (measurable_id.add measurable_const) hD)
    (fun x hx ↦ measure_ne_top_of_subset (hS x hx) hh)] at hle
  have he (x : E) : μ.real (V x) = μ.real D :=
    congrArg ENNReal.toReal (measure_preimage_add_right μ _ _)
  simpa only [he,Finset.sum_const,nsmul_eq_mul] using hle

structure Shifts (E : Type*) [NormedAddCommGroup E] (D : Set (I → ℝ)) (s r : ℝ) where
  move : E → I → ℝ
  bound : ∀ x : E, ‖x‖ ≤ 1 → ∀ i, |move x i| ≤ r
  separate : ∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ u ∈ D, ∀ v ∈ D,
    u - v = move x - move y → dist x y ≤ s

theorem volume_small [Fintype I] (hD : MeasurableSet D) (hsub : D ⊆ cube I)
    (hr : 0 < r) (hk : (Fintype.card I:ℝ)*r ≤ 1) (hs : 0 < s)
    (σ : Shifts E D s r) :
    (volume : Measure (I → ℝ)).real D ≤ exp 2 * s^finrank ℝ E := by
  rcases le_total s 1 with hs'|hs'
  · obtain ⟨A,ha,_⟩ := mesh (E := E) (S := closedBall 0 1) Subset.rfl hs hs'
    have hb (x : E) (hx : x ∈ A) : ‖x‖ ≤ 1 := by simpa using mem_closedBall.mp (ha.1 hx)
    have hj := translated hD hsub A σ.move hr hk (fun x hx ↦ σ.bound x (hb x hx))
      (fun x hx y hy hxy u hu v hv he ↦
        (ha.2.1 x hx y hy hxy).not_ge (σ.separate x y (hb x hx) (hb y hy) u hu v hv he))
    have hl := lower_card ha hs zero_le_one
    rw [one_pow] at hl
    have hm := mul_le_mul_of_nonneg_right hl
      (show 0 ≤ (volume : Measure (I → ℝ)).real D from ENNReal.toReal_nonneg)
    linarith only [hm,mul_le_mul_of_nonneg_right hj (pow_nonneg hs.le (finrank ℝ E))]
  · apply (measureReal_mono hsub isCompact_Icc.measure_lt_top.ne).trans
    rw [real_cube]
    exact one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (one_le_pow₀ hs')

theorem local_small (s₀ : Finset I) {F : Set (s₀ → ℝ)} (hF : MeasurableSet F)
    (hr : 0 < r) (hk : (s₀.card:ℝ)*r ≤ 1) (hs : 0 < s)
    (σ : Shifts E (F ∩ cube s₀) s r) :
    risk (s₀.restrict ⁻¹' F) ≤ exp 2 * s^finrank ℝ E := by
  rw [risk_local s₀ hF]
  apply volume_small (hF.inter measurableSet_Icc) inter_subset_right hr _ hs σ
  simpa using hk

end Select

end RobustWave
