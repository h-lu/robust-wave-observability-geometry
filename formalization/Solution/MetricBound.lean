module

public import Solution.SpatialGrad

/-! Coordinate estimates for the genuine inverse metric contraction. Cauchy–Schwarz applies to each row of the full differential at the point in question. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]


theorem gForm_nonneg (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target) (v : Vec d) :
    0 ≤ gForm B p y v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (gForm_pos B hy hv).le

theorem sharp_nonneg (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (l : Vec d →L[ℝ] ℝ) : 0 ≤ l (sharp B p y l) := by
  rw [← sharp_apply B hy l]
  exact gForm_nonneg B hy _

theorem metric_cs (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (l : Vec d →L[ℝ] ℝ) (v : Vec d) :
    l v ^ 2 ≤ l (sharp B p y l) * gForm B p y v v := by
  by_cases hl : l = 0
  · simp [hl]
  let w := sharp B p y l
  have hz := gForm_nonneg B hy (l v • w - l w • v)
  have ha : gForm B p y w = l := ContinuousLinearMap.ext (sharp_apply B hy l)
  have hb : gForm B p y v w = l v := by rw [gForm_symm,ha]
  simp only [map_sub,map_smul,sub_apply,smul_apply,ha,hb,smul_eq_mul] at hz
  apply le_of_mul_le_mul_left _ (sharp_pos B hy hl)
  change l w * _ ≤ l w * (l w * _)
  linarith only [hz]

theorem grad_component_le (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (L : Vec d →L[ℝ] Vec n) (i : Fin n) (v : Vec d) :
    (L v i)^2 ≤ gradPairAt B p y L L * gForm B p y v v := by
  rw [gradPairAt_components]
  refine (metric_cs B hy ((EuclideanSpace.proj i).comp L) v).trans
    (mul_le_mul_of_nonneg_right ?_ (gForm_nonneg B hy _))
  exact Finset.single_le_sum (f := fun k ↦ ((EuclideanSpace.proj k).comp L)
      (sharp B p y ((EuclideanSpace.proj k).comp L)))
    (fun _ _ ↦ sharp_nonneg B hy _) (Finset.mem_univ _)

set_option synthInstance.maxHeartbeats 120000 in
theorem grad_component_bound (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (L : Vec d →L[ℝ] Vec n) (i : Fin n) (v : Vec d) :
    ‖L v i‖ ≤ Real.sqrt ‖gForm B p y‖ * Real.sqrt (gradPairAt B p y L L) * ‖v‖ := by
  have h := gradPairAt_nonneg B hy L
  have hv := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((gForm B p y).le_opNorm₂ v v))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt h,Real.sq_sqrt (norm_nonneg (gForm B p y))]
  refine (grad_component_le B hy L i v).trans ?_
  exact (mul_le_mul_of_nonneg_left hv h).trans_eq (by ring)

end RobustWave
