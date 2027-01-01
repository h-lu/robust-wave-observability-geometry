module

public import Solution.FanCore

/-! A uniform quadratic gain along tangent null lines. The computation uses the explicit forward branch at both ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

variable {a b c r s t : ℝ} {v w x : Vec d}

theorem exp_growth (hs : -1 ≤ s) : 1+s+s^2/4 ≤ exp s := by
  have hp : 0 ≤ s/2 + 1 := by linarith
  have hh := pow_le_pow_left₀ hp (add_one_le_exp (s/2)) 2
  rw [pow_two (exp _),← exp_add,add_halves] at hh
  linarith

theorem step_quad (hc : 0 < c) (ht : |12*c*t| ≤ 1) :
    fall c (s+t) ≤ fall c s + (1+factor c s)*t - 3*c*factor c s*t^2 := by
  have hu := exp_growth (s := -12*c*t) (by linarith [(abs_le.mp ht).2])
  unfold fall factor
  rw [mul_add (-12*c),exp_add]
  have hm := mul_le_mul_of_nonneg_left hu (exp_pos (-12*c*s)).le
  field_simp
  rw [show -12*c*s = -(s*12*c) by ring, show -12*c*t = -(t*12*c) by ring] at hm
  linarith only [hm]

theorem factor_upper (hs : 2 ≤ c*s) : factor c s ≤ 1/2 := by
  change exp (-12*c*s) ≤ _
  rw [show -12*c*s = -(12*c*s) by ring,exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
  norm_num
  linarith [add_one_le_exp (12*c*s)]

theorem factor_gain (hs : 2 ≤ c*s) (ht : 1/(1+factor c s) ≤ t) :
    factor c s / 8 ≤ 3*factor c s * t^2 - (1-t^2) := by
  let f := factor c s
  have hp : 0 < f := exp_pos _
  have hu : f ≤ 1/2 := factor_upper hs
  have hv : 1 ≤ t * (1+f) := (div_le_iff₀ (by positivity : 0 < 1+f)).mp ht
  have ht' : 1/2 ≤ t := by
    have h₀ := (by positivity : 0 < 1/(1+f)).trans_le ht
    nlinarith
  have hx : 1 ≤ t^2*(1+f)^2 := by rw [← mul_pow]; nlinarith
  have hl : (1+f)^2 ≤ 1+3*f-f/2 := by nlinarith
  have hy := hx.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg t))
  change f/8 ≤ 3*f*t^2 - (1-t^2)
  nlinarith [mul_le_mul_of_nonneg_right (show 1/4 ≤ t^2 by nlinarith) hp.le]

theorem raw_gain (hc : 0 < c) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hs : 2 < c*⟪v,x⟫)
    (hl : 1/(1+factor c ⟪v,x⟫) ≤ ⟪v,w⟫)
    (hd : slopeAt v x c (1+factor c ⟪v,x⟫) w = 1)
    (a : ℝ) (ht : |t| ≤ 1/(12*c)) :
    height a c v x - t + c * factor c ⟪v,x⟫/8 * t^2 ≤ height a c v (x+t • w) := by
  have hu : |12*c*(t*⟪v,w⟫)| ≤ 1 := by
    rw [abs_mul,abs_mul t,abs_of_pos (by positivity : 0 < 12*c)]
    have hh := abs_real_inner_le_norm v w
    rw [hv,hw,mul_one] at hh
    rw [mul_comm (12*c),← le_div_iff₀ (by positivity : 0 < 12*c)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans ht
  have hs' : 1 ≤ c*⟪v,x+t • w⟫ := by
    rw [inner_add_right,real_inner_smul_right]
    linarith [(abs_le.mp hu).1]
  have hh := step_quad (s := ⟪v,x⟫) hc hu
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (factor_gain hs.le hl) hc.le) (sq_nonneg t)
  rw [emerge (by linarith : 1 ≤ c*⟪v,x⟫),emerge hs',raw,raw,extra,extra,
    inner_add_right,real_inner_smul_right,norm_add_sq_real,norm_smul,hw,mul_one,
    Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  unfold slopeAt at hd
  linarith only [hh,hg,congrArg (fun y : ℝ ↦ t*y) hd]

end StarFront

end RobustWave
