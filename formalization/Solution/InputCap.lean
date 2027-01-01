module

public import Solution.MonotoneCost

/-! When a nonnegative penalty is paid outside the input interval, the derivative cannot have a null tangent. -/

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

namespace Axes
variable {P : Axes}


def cap (m b η x : ℝ) := η^2 * Real.smoothTransition ((x-m^2)/(b^2-m^2))
def clipped (P : Axes) (m b η : ℝ) (z : ℝ × ℝ) := P.cost z + cap m b η (z.1^2)
variable {η : ℝ}

theorem cap_nn (m b η x : ℝ) : 0 ≤ cap m b η x :=
  mul_nonneg (sq_nonneg _) (Real.smoothTransition.nonneg _)

theorem cap_smooth (m b η : ℝ) : ContDiff ℝ ∞ (cap m b η) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem cap_mono (hm : 0 < m) (hb : m < b) (η : ℝ) : Monotone (cap m b η) := by
  intro x y h
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (show x-m^2 ≤ y-m^2 by linarith) (by nlinarith))

theorem cap_zero (hm : 0 < m) (hb : m < b) (ht : |t| < m) (η : ℝ) : cap m b η (t^2) = 0 := by
  have h : t^2 < m^2 := (sq_abs t).symm.trans_lt (by nlinarith [abs_nonneg t])
  rw [cap,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (by nlinarith)),mul_zero]

theorem cap_out (hm : 0 < m) (hb : m < b) (ht : b ≤ |t|) (η : ℝ) : cap m b η (t^2) = η^2 := by
  have h : b^2 ≤ t^2 := (pow_le_pow_left₀ (hm.trans hb).le ht 2).trans_eq (sq_abs t)
  rw [cap,Real.smoothTransition.one_of_one_le
    ((one_le_div (by nlinarith : 0 < b^2-m^2)).mpr (by linarith)),mul_one]

theorem Valid.clipped_reg (h : P.Valid C s) (hp : P.Smooth) (m b η t : ℝ) :
    ContDiffAt ℝ ∞ (P.clipped m b η) (t,s) :=
  (h.cost_smooth hp t).add ((cap_smooth m b η).contDiffAt.comp _ (contDiffAt_fst.pow 2))

theorem Valid.clipped_in (h : P.Valid C s) (hp : P.Smooth) (m b η t : ℝ) :
    fderiv ℝ (P.clipped m b η) (t,s) (1,0) =
      P.Q s*(t-P.f s) + deriv (cap m b η) (t^2) * (2*t) := by
  have ht : Along Prod.fst (t,s) ((1:ℝ),(0:ℝ)) 1 0 :=
    Along.linear (ContinuousLinearMap.fst ℝ ℝ ℝ) _ _
  have ha := ht.sq.post (φ:=cap m b η) ((cap_smooth m b η).contDiffAt.of_le (by simp))
  have he := DFunLike.congr_fun (((h.cost_smooth hp t).differentiableAt (by simp)).hasFDerivAt.fun_add
    (ha.reg.differentiableAt (by norm_num)).hasFDerivAt).fderiv ((1:ℝ),(0:ℝ))
  rw [add_apply,h.df_in hp,ha.first,mul_one] at he
  exact he

theorem Valid.tangent_range (h : P.Valid C s) (ha : a ∈ J 1) (hc : 0 ≤ x*d)
    (hz : R^2 + P.Q s*x^2 ≤ P.w s^2) (ht : P.Q s*x+d = R*a) :
    |x| ≤ 2*(P.H s-P.w s) := by
  have hh := h.Hpos
  have he := h.Epos
  have hf := sub_pos.mpr h.Elt
  have hq := h.qpos
  have h₁ : (P.Q s*x)^2 ≤ R^2 := by
    have h₂ : (R*a)^2 ≤ R^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (le_sq_one ha)
    rw [←ht] at h₂
    nlinarith only [h₂,mul_nonneg hq.le hc,sq_nonneg d]
  have h₂ : (P.Q s^2 + P.Q s)*x^2 ≤ P.w s^2 := by nlinarith only [h₁,hz]
  have h₃ : (P.Q s^2+P.Q s)*(P.H s*(1-P.E s))^2 = P.w s^2 := by
    rw [h.width,Q]
    field_simp
    ring
  have h₄ := le_of_mul_le_mul_left (h₂.trans_eq h₃.symm) (add_pos_of_nonneg_of_pos (sq_nonneg _) hq)
  refine ((sq_le_sq₀ (abs_nonneg x) (mul_pos hh hf).le).mp ((sq_abs x).trans_le h₄)).trans ?_
  apply le_of_mul_le_mul_left _ hh
  nlinarith only [h.width,sq_nonneg (P.H s - P.w s)]

end Axes

end Profile

end RobustWave
