module

public import Solution.TimeTransfer

/-! A negative cost derivative throughout the nonpositive region and a uniform lower bound for localization. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}


structure Fits (τ : TimeCost) (C b η s : ℝ) : Prop where
  regular : ∀ t, ContDiffAt ℝ ∞ τ (t,s)
  transfer : ∀ t, Transfers τ C t s
  inside : ∀ t, τ (t,s) ≤ 0 → t ∈ Ioo (-b) b
  short : ∀ t, -(η^2)/2 < τ (t,s)

namespace Axes
variable {P : Axes} {η : ℝ}

theorem Valid.short (h : P.Valid C s) (hw : P.w s < η) (t : ℝ) : -(η^2)/2 < P.cost (t,s) := by
  have hi := pow_lt_pow_left₀ hw h.positive.le (by norm_num : (2:ℕ) ≠ 0)
  exact lt_of_lt_of_le (by linarith) (h.lower t)

theorem FarAt.fits (h : P.FarAt C b η s) (hp : P.Smooth) : Fits P.cost C b η s := by
  refine ⟨h.cost_smooth hp,h.transfers hp,?_,h.toValid.short h.short⟩
  intro t ht
  have hd := h.displacement ht
  rw [h.center,sub_zero] at hd
  exact abs_lt.mp (hd.trans_lt h.high)

theorem FarAt.derivative (h : P.FarAt C b η s) (hp : P.Smooth)
    (ht : P.cost (t,s) ≤ 0) : fderiv ℝ P.cost (t,s) (0,1) < 0 := by
  rw [h.df_out hp,rate,h.fixed,mul_zero,sub_zero,sub_neg]
  have hh := h.Hpos
  have he := h.Epos
  have hf := sub_pos.mpr h.Elt
  have hg := h.growth
  rcases le_or_gt (P.B s) 0 with hb|hb
  · have hq : q₁ (P.H s) (P.E s) (P.B s) ≤ 0 := by
      rw [q₁]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb) (by positivity)
    exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _)) (by norm_num))
        (mul_pos (sq_pos_of_pos h.positive) hg)
  have hq : 0 < q₁ (P.H s) (P.E s) (P.B s) := by unfold q₁; positivity
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.width_bound ht) hq.le) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [h.width,q₁,Axes.B]
  field_simp
  nlinarith only [h.rising]

end Axes

end Profile

end RobustWave
