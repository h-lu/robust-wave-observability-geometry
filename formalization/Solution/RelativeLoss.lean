module

public import Solution.LengthBlocks

/-! A scalar bound for directional alignment, uniform up to longitudinal endpoints and valid for either choice of sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)



variable {H a b u v l X Y : ℝ}

theorem root_error (_h : 0 ≤ H) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : |v^2-u^2| ≤ H*u^2) :
    |v-u| ≤ H*u := by
  rcases hu.eq_or_lt with rfl|hu
  · simp [abs_of_nonneg (sq_nonneg v)] at he
    have hz : v = 0 := by nlinarith
    simp [hz]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ v+u by positivity)] at he
  apply le_of_mul_le_mul_right _ hu
  calc
    |v-u| * u ≤ |v-u| * (v+u) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := by rw [mul_comm |v-u|,mul_assoc H,←sq]; exact he

theorem relative_loss (h : 0 ≤ H)
    (hx : |X-u^2| ≤ H*u^2) (hy : |Y-b^2| ≤ H*b^2)
    (he : |v-u| ≤ H*u) (l : ℝ) :
    l^2*X + Y - 2*l*b*v ≤ (b-l*u)^2 + 2*H*((l*u)^2+b^2) := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (sq_nonneg l)
  have h₂ : |2*l*b*(v-u)| ≤ H*((l*u)^2+b^2) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    have h₃ := mul_nonneg h (sq_nonneg (|l| * u - |b|))
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at h₃
    nlinarith only [h₃]
  nlinarith only [h₁,(abs_le.mp hy).2,(abs_le.mp h₂).1]

end Rays

end RobustWave
