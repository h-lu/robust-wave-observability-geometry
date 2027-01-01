module

public import Solution.FamilyUniform
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A flat transition with strictly positive derivative between the two plateaus, and a smooth extension of inverse squares. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer

open Real

theorem glue_deriv (t : ℝ) :
    HasDerivAt expNegInvGlue ((t⁻¹)^2 * expNegInvGlue t) t := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t

theorem transition_strict {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    0 < deriv smoothTransition t := by
  have h := (glue_deriv (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have d := (glue_deriv t).div ((glue_deriv t).add h) (smoothTransition.pos_denom t).ne'
  change 0 < deriv (expNegInvGlue / (expNegInvGlue + expNegInvGlue ∘ HSub.hSub (1:ℝ))) t
  rw [d.deriv]
  have h₁ := expNegInvGlue.pos_of_pos ht
  have h₂ := expNegInvGlue.pos_of_pos (sub_pos.mpr ht')
  apply div_pos _ (sq_pos_of_pos (add_pos h₁ h₂))
  simp only [Pi.add_apply,Function.comp_apply]
  convert show 0 < (t⁻¹)^2 * expNegInvGlue t * expNegInvGlue (1-t) +
    ((1-t)⁻¹)^2 * expNegInvGlue (1-t) * expNegInvGlue t from by positivity using 1
  ring

def ramp (s : ℝ) := smoothTransition (2*s - 1/2)

theorem ramp_reg : ContDiff ℝ ∞ ramp :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s : ℝ ↦ 2*s-1/2))

theorem ramp_mem (s : ℝ) : ramp s ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem ramp_zero {s : ℝ} : ramp s = 0 ↔ s ≤ 1/4 := by
  rw [ramp,smoothTransition.zero_iff_nonpos]
  constructor <;> intro h <;> linarith

theorem ramp_one {s : ℝ} : ramp s = 1 ↔ 3/4 ≤ s := by
  rw [ramp,smoothTransition.eq_one_iff_one_le]
  constructor <;> intro h <;> linarith

theorem ramp_strict {s : ℝ} (h : ramp s ≠ 0) (h' : ramp s ≠ 1) : 0 < deriv ramp s := by
  have a := lt_of_not_ge (mt ramp_zero.mpr h)
  have b := lt_of_not_ge (mt ramp_one.mpr h')
  have d := (smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (2*s-1/2)
  have e := d.hasDerivAt.comp s (((hasDerivAt_id' s).const_mul 2).sub_const (1/2))
  exact e.deriv.symm ▸ mul_pos (transition_strict (t := 2*s-1/2)
    (by linarith) (by linarith)) (by norm_num)

def safe (x : ℝ) := x + (1 - smoothTransition (2*x)) * (1 - x)

theorem safe_pos (x : ℝ) : 0 < safe x := by
  unfold safe
  rcases le_or_gt x 0 with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith : 2*x ≤ 0)]
    linarith
  rcases le_or_gt 1 (2*x) with h'|h'
  · rw [smoothTransition.one_of_one_le h']
    linarith
  exact add_pos_of_pos_of_nonneg h (mul_nonneg
    (sub_nonneg.mpr (smoothTransition.le_one _)) (by linarith))

theorem safe_id {x : ℝ} (h : 1/2 ≤ x) : safe x = x := by
  rw [safe,smoothTransition.one_of_one_le (by linarith : 1 ≤ 2*x)]
  ring

theorem safe_reg : ContDiff ℝ ∞ safe := by
  have he : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold safe
  fun_prop

end Layer

end RobustWave
