module

public import Solution.TraceSigns

/-! Travel bounds for two signed heights with opposite slopes and a one-sided error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Vertical

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E × ℝ → ℝ} {s : ℝ}


variable {a b t k e m : ℝ}

theorem travel (hab : a*b < 0) (ha : |a| ≤ k) (hb : |b|⁻¹ ≤ k)
    (hs : 0 ≤ s*a) (ht : -e ≤ t*b) (he : 0 ≤ e) (hm : |t-s| ≤ m) :
    |t| ≤ m+e*k ∧ s*a ≤ (m+(m+e*k))*k := by
  have hk := (abs_nonneg _).trans ha
  have hn := right_ne_zero_of_mul hab.ne
  have hsb : s*b ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero (left_ne_zero_of_mul hab.ne))
    linarith only [mul_nonpos_of_nonneg_of_nonpos hs hab.le]
  have hm' := (abs_nonneg _).trans hm
  have hu : |t*b| ≤ m*|b| + e := by
    have h := (le_abs_self ((t-s)*b)).trans (show |(t-s)*b| ≤ m*|b| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg b))
    apply abs_le.mpr
    constructor
    · linarith only [ht,mul_nonneg hm' (abs_nonneg b)]
    linarith only [h,hsb,he]
  rw [abs_mul] at hu
  have hy : |t| ≤ m+e*k := by
    have hh := mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr (abs_nonneg b))
    rw [add_mul,mul_inv_cancel_right₀ (abs_ne_zero.mpr hn),
      mul_inv_cancel_right₀ (abs_ne_zero.mpr hn)] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb he))
  refine ⟨hy,(le_abs_self _).trans ?_⟩
  rw [abs_mul]
  apply mul_le_mul _ ha (abs_nonneg a) (by positivity)
  rw [abs_sub_comm] at hm
  simpa only [sub_add_cancel] using (abs_add_le (s-t) t).trans (add_le_add hm hy)

end Rays.Vertical

end RobustWave
