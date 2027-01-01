module

public import Solution.DirectionalPull
public import Solution.ModeIVP

/-! Smooth interpolation of radial decay between adjacent rates. A single primitive specifies both the accumulated decrease and the matching exponent at the two ends. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

def primitive := timePrim 0 ramp

theorem primitive_reg : Sm primitive := smooth_primitive ramp_reg (timePrim_deriv ramp_reg 0)

variable {t w k l : ℝ}

theorem prim_start (h : t ≤ 1/4) : primitive t = 0 := by
  have e : EqOn ramp (fun _ ↦ 0) (uIcc 0 t) := fun x hx ↦ ramp_zero.mpr
    (hx.2.trans (max_le (by norm_num) h))
  change (∫ x in (0:ℝ)..t, ramp x) = _
  rw [intervalIntegral.integral_congr e]
  simp

theorem prim_end (h : 3/4 ≤ t) : primitive t = primitive 1 + (t-1) := by
  have e : EqOn ramp (fun _ ↦ 1) (uIcc 1 t) := fun x hx ↦ ramp_one.mpr
    ((le_min (by norm_num) h).trans hx.1)
  unfold primitive timePrim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ramp_reg.continuous.intervalIntegrable 0 1) (ramp_reg.continuous.intervalIntegrable 1 t),
    intervalIntegral.integral_congr e,intervalIntegral.integral_const,smul_eq_mul,mul_one]

theorem prim_one : 0 ≤ primitive 1 :=
  intervalIntegral.integral_nonneg zero_le_one (fun u _ ↦ (ramp_mem u).1)

def exponent (w k l t : ℝ) := -w * (k*t + (l-k)*primitive t)
def decrease (w k l : ℝ) := -exponent w k l 1

theorem exponent_reg (w k l : ℝ) : Sm (exponent w k l) := by
  have h := primitive_reg
  unfold exponent
  fun_prop

theorem exponent_deriv (w k l t : ℝ) : HasDerivAt (exponent w k l)
    (-w*(k + (l-k)*ramp t)) t := by
  have h := (((hasDerivAt_id' t).const_mul k).add
    ((timePrim_deriv ramp_reg 0 t).const_mul (l-k))).const_mul (-w)
  simpa only [mul_one] using! h

theorem decrease_ge (hw : 0 < w) (hk : k ≤ l) : w*k ≤ decrease w k l := by
  simp only [decrease,exponent,mul_one,neg_mul,neg_neg]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr hk) prim_one)) hw.le

theorem exponent_start (w k l : ℝ) (h : t ≤ 1/4) :
    exponent w k l t = -k*(w*t) := by
  rw [exponent,prim_start h]
  ring

theorem exponent_end (w k l : ℝ) (h : 3/4 ≤ t) :
    exponent w k l t = -decrease w k l - l*(w*t-w) := by
  unfold decrease exponent
  rw [prim_end h]
  ring

end Layers

end RobustWave
