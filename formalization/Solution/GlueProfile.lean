module

public import Solution.Reparametrize
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth positive-side convex profile for the patch. The derivative formulas use Mathlib's expNegInvGlue. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

/-- Smooth across s = -α, equal to zero to the left, strictly increasing
and strictly convex to the right. -/
def profile (α s : ℝ) := (s+α) * expNegInvGlue (s+α)

theorem profile_smooth (α : ℝ) : ContDiff ℝ ∞ (profile α) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ ↦ s+α) := contDiff_id.add contDiff_const
  exact h.mul (expNegInvGlue.contDiff.comp h)

theorem profile_zero {α s : ℝ} (h : s ≤ -α) : profile α s = 0 := by
  rw [profile,expNegInvGlue.zero_of_nonpos (by linarith : s + α ≤ 0),mul_zero]

theorem profile_pos {α s : ℝ} : 0 < profile α s ↔ -α < s := by
  constructor
  · intro h
    exact lt_of_not_ge fun he ↦ h.ne' (profile_zero he)
  · intro h
    have he : 0 < s + α := by linarith
    exact mul_pos he (expNegInvGlue.pos_of_pos he)

theorem profile_nonneg (α s : ℝ) : 0 ≤ profile α s := by
  rcases le_or_gt s (-α) with h | h
  · exact (profile_zero h).ge
  exact (profile_pos.mpr h).le

theorem profile_deriv (α s : ℝ) :
    deriv (profile α) s = (1 + (s+α)⁻¹) * expNegInvGlue (s+α) := by
  have hd : HasDerivAt expNegInvGlue ((s+α)⁻¹ ^ 2 * expNegInvGlue (s+α)) (s+α) := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (s+α)
  have h := (hasDerivAt_id' s).add_const α
  rw [show profile α = (fun t ↦ t + α) * (expNegInvGlue ∘ (fun t ↦ t + α)) from rfl,
    (h.mul (hd.comp s h)).deriv]
  simp only [Function.comp_apply,mul_one,one_mul]
  rcases eq_or_ne (s+α) 0 with ha | ha
  · simp [ha]
  field_simp

theorem profile_second (α s : ℝ) :
    deriv (deriv (profile α)) s = (s+α)⁻¹ ^ 3 * expNegInvGlue (s+α) := by
  have hd : HasDerivAt (fun t : ℝ ↦ (1+t⁻¹) * expNegInvGlue t)
      ((s+α)⁻¹ ^ 3 * expNegInvGlue (s+α)) (s+α) := by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1+Polynomial.X) (s+α)
    convert h using 1
    · ext
      simp
    · simp [pow_succ]
  rw [funext (profile_deriv α)]
  simpa only [mul_one,Function.comp_def] using (hd.comp s ((hasDerivAt_id' s).add_const α)).deriv

theorem profile_deriv_pos {α s : ℝ} (h : 0 < profile α s) : 0 < deriv (profile α) s := by
  have hh : 0 < s+α := by linarith [profile_pos.mp h]
  rw [profile_deriv]
  exact mul_pos (by positivity) (expNegInvGlue.pos_of_pos hh)

theorem profile_convex {α s : ℝ} (h : 0 < profile α s) :
    0 ≤ deriv (deriv (profile α)) s := by
  have hh : 0 < s+α := by linarith [profile_pos.mp h]
  rw [profile_second]
  exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)

end RobustWave
