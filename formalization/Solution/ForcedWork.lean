module

public import Solution.WaveGrowth

/-! Control of truncated work in the presence of a forcing error, with a real, nonnegative measurable majorant in time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable {μ M E Q R : ℝ}

theorem forced_sum {κ a x v f : ι → ℝ}
    (hp : 1 ≤ μ) (hk : ∀ i, 1 ≤ κ i) (hw : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (he : HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i) (v i)) E)
    (hq : HasSum (fun i ↦ (μ^2*x i - f i)^2) Q) (hQ : Q ≤ 8*μ^2*E + 2*R) (hr : 0 ≤ R)
    (S : Finset ι) : |∑ i ∈ S, modeWork μ (a i) (x i) (v i) (f i)| ≤ 9*μ*E + 2*R := by
  have hμ := zero_lt_one.trans_le hp
  refine weightedWork_sum_aux hμ hk hw he hq ?_ S
  linarith only [hQ,le_mul_of_one_le_left hr hp]

theorem forced_power (hμ : μ^2 = 1 + M)
    {x v : G} (hv : ‖v‖ ≤ M * ‖x‖ + R) (b : HilbertBasis ι ℝ G)
    (he : μ^2 * ‖x‖^2 ≤ E) :
    ∃ Q, HasSum (fun i ↦ (μ^2*⟪b i,x⟫ - ⟪b i,v⟫)^2) Q ∧ Q ≤ 8*μ^2*E + 2*R^2 := by
  refine ⟨‖μ^2 • x - v‖^2,?_,?_⟩
  · simpa only [inner_sub_right,real_inner_smul_right] using parseval_power b (μ^2 • x - v)
  have h : ‖μ^2 • x - v‖ ≤ 2*μ^2*‖x‖ + R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hμ]
    linarith [norm_nonneg x]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg μ),sq_nonneg (2*μ^2*‖x‖-R)]

end RobustWave
