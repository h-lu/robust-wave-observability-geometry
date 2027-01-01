module

public import Solution.ModalEquations
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal

/-! Parseval identities for ordinary and bounded diagonal quadratic forms on a real Hilbert basis. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
local notation "D" => lp (fun _ : ι ↦ ℝ) ⊤

theorem parseval_power (b : HilbertBasis ι ℝ G) (x : G) :
    HasSum (fun i ↦ ⟪b i,x⟫^2) (‖x‖^2) := by
  have h := b.hasSum_inner_mul_inner x x
  simp_rw [real_inner_self_eq_norm_sq,real_inner_comm _ x,← sq] at h
  exact h

theorem diagonal_power (b : HilbertBasis ι ℝ G) (m : D) (x : G) :
    HasSum (fun i ↦ m i * ⟪b i,x⟫^2) ⟪x,b.diagonal m x⟫ := by
  convert! b.hasSum_inner_mul_inner x (b.diagonal m x) using 1
  funext i
  rw [real_inner_comm _ x,← b.repr_apply_apply (b.diagonal m x),b.repr_diagonal,
    b.repr_apply_apply]
  ring

theorem diagonal_estimate (b : HilbertBasis ι ℝ G) (m : D) {K : ℝ}
    (hm : ∀ i, m i ∈ Icc (1:ℝ) K) (x : G) :
    ⟪x,b.diagonal m x⟫ ∈ Icc (‖x‖^2) (K*‖x‖^2) := by
  have hp := parseval_power b x
  have h := diagonal_power b m x
  exact ⟨hasSum_le (fun i ↦ le_mul_of_one_le_left (sq_nonneg _) (hm i).1) hp h,
    hasSum_le (fun i ↦ mul_le_mul_of_nonneg_right (hm i).2 (sq_nonneg _)) h (hp.mul_left _)⟩

theorem shifted_power {M μ : ℝ} (hμ : μ^2 = 1+M)
    {x v : G} (hv : ‖v‖ ≤ M * ‖x‖) (b : HilbertBasis ι ℝ G) {E : ℝ}
    (he : μ^2 * ‖x‖^2 ≤ E) :
    ∃ Q, HasSum (fun i ↦ (μ^2*⟪b i,x⟫ - ⟪b i,v⟫)^2) Q ∧ Q ≤ 4*μ^2*E := by
  refine ⟨‖μ^2 • x - v‖^2,?_,?_⟩
  · simpa only [inner_sub_right,real_inner_smul_right] using parseval_power b (μ^2 • x - v)
  have h : ‖μ^2 • x - v‖ ≤ 2*μ^2*‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hμ]
    linarith [norm_nonneg x]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  convert! mul_le_mul_of_nonneg_left he (show 0 ≤ 4*μ^2 by positivity) using 1
  ring

end RobustWave
