module

public import Solution.CloseBase

/-! The rescaled unequal-axis loss in variables that remain bounded as the short axis tends to zero. -/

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

variable {ι : Type*} {m₀ : Filter ι} {μ : Ultrafilter ι}
  {a' b' c' d' e' f' g' h' j' k' l' n' q' r' s' t' u' v' w' x' y' z' : ι → ℝ}
  {A' B' C' D' E' G' H' K' L' P' Q' R' S' W' Z' : ι → ℝ}


def factor (a j B : ℝ) := 1+2*B+(1-a^2)*j*B^2
def longSq (E a B : ℝ) := 1-E*factor a (ratio E a) B
def longZ (E a B : ℝ) := √(longSq E a B)
def longCost (a n q j B Z : ℝ) :=
  (1-a^2)/(1+q) + q*n^2 + q*(1+n^2)*B - n^2*factor a j B/(1+Z)

theorem long_angle (he : 0 < E) (ha : a ∈ J 1) (hb : 0 < longSq E a B) :
    angle E a B 0 1 ^2+(1-a^2)*longZ E a B^2 = 1 := by
  have hn := rad_pos he ha
  have hh : angle E a B 0 1 ^ 2 = rad E a ^2 + 2*(1-a^2)*E*B +
      (1-a^2)^2*E*(ratio E a)*B^2 := by
    rw [angle,ratio]
    field_simp
    ring
  rw [hh,longZ,sq_sqrt hb.le,longSq,factor,rad_sq he ha]
  ring

theorem ax_nonneg (he : 0 < E) (ha : a ∈ J 1) (hp : 0 ≤ a) : 0 ≤ ax E a :=
  div_nonneg hp (rad_pos he ha).le

theorem long_difference (he : 0 < E) (ha : a ∈ J 1) (hp : 0 ≤ a) (hb : 0 < longSq E a B) :
    (longZ E a B - 1*mixed E a B 0 1)/ratio E a =
      longCost a (rad E a) (ax E a) (ratio E a) B (longZ E a B) := by
  have hz : 0 < 1+longZ E a B := add_pos zero_lt_one (sqrt_pos.mpr hb)
  have hq : 0 < 1+ax E a := add_pos_of_pos_of_nonneg zero_lt_one (ax_nonneg he ha hp)
  have h₁ : 1-ax E a = (1-a^2)/(1+ax E a)*ratio E a := by
    rw [div_mul_eq_mul_div,eq_div_iff hq.ne']
    linarith [ax_sq he ha]
  have h₂ : 1-longZ E a B = ratio E a * (rad E a^2 * factor a (ratio E a) B/(1+longZ E a B)) := by
    rw [← mul_div_assoc,←mul_assoc,ratio_mul he ha,eq_div_iff hz.ne',mul_comm,←sq_sub_sq,
      longZ,sq_sqrt hb.le,longSq]
    ring
  rw [div_eq_iff (ratio_pos he ha).ne',mixed,longCost]
  linear_combination h₁ - h₂ - ax E a * (ratio_mul he ha)

theorem ratio_mem (he : 0 < E) (he' : E ≤ 1) (ha : a ∈ J 1) : ratio E a ∈ Icc (0:ℝ) 1 := by
  refine ⟨(ratio_pos he ha).le,(div_le_one (sq_pos_of_pos (rad_pos he ha))).mpr ?_⟩
  rw [rad_sq he ha]
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr he')]

theorem ax_mem (he : 0 < E) (ha : a ∈ J 1) (h : 0 ≤ a) : ax E a ∈ Icc (0:ℝ) 1 := by
  have hs := mul_nonneg (sub_nonneg.mpr (le_sq_one ha)) (ratio_pos he ha).le
  exact ⟨ax_nonneg he ha h,by nlinarith only [hs,ax_sq he ha,sq_nonneg (ax E a-1)]⟩

end Profile

end RobustWave
