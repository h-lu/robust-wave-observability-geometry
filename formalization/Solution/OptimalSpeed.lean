module

public import Solution.SquareCompletion

/-! The chosen signed speed absorbs both velocity losses, with a strict curvature margin. -/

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


theorem complete_square (he : 0 < E) (he' : E < 1) (ha : a ∈ J 1)
    (K H B c g D G l : ℝ) :
    (angle E a B c g - l*a)^2 + trimmed K H E (ax E a) B c g D G l =
      rad E a^2/(1-E)*(l-mixed E a B c g)^2 - E*ratio E a*gain K H E a B D G := by
  have hf := (sub_pos.mpr he').ne'
  have hh := raw_square (1-E) (rad E a) (l-c) (ax E a) K H B g D G
  dsimp only at hh
  rw [←ratio_formula he ha,sub_sub_cancel,show rad E a^2*ratio E a = E from
    (mul_comm _ _).trans (ratio_mul he ha),←gain_shift he ha,←mix_shift he ha] at hh
  rw [angle_shift he ha,trimmed]
  apply mul_left_cancel₀ hf
  rw [mul_add,mul_add,←mul_assoc,mul_div_cancel₀ _ hf,mul_sub (1-E) (_ * _),
    ←mul_assoc (1-E) (_ / _),mul_div_cancel₀ _ hf]
  linear_combination hh

theorem combine_squares (h : 0 < f) (hu : n+f*u^2=1) (S z : ℝ) :
    let l := n*S+f*u*z
    n/f*(l-S)^2 + (z-l*u)^2 = n*(z-u*S)^2 := by
  dsimp only
  rw [show n = 1-f*u^2 by linarith]
  field_simp
  ring

theorem velocity_square (he : 0 < E) (he' : E < 1) (ha : a ∈ J 1) (S z : ℝ) :
    rad E a^2/(1-E)*(speed E a S z-S)^2 + (z-speed E a S z*side a)^2 =
      rad E a^2*(z-side a*S)^2 := by
  exact combine_squares (sub_pos.mpr he') (by rw [side_sq ha,rad_sq he ha]; ring) S z

theorem scaled_expense (he : 0 < E) (ha : a ∈ J 1) (C H S l z : ℝ) :
    E*ratio E a*expense C H (ratio E a) S l (side a) z =
    rad E a^2*(z-side a*S)^2 + C*(H^2*E*ratio E a)*((l*side a)^2+z^2) := by
  have hj := ratio_pos he ha
  rw [expense,mul_add,div_pow,show E*ratio E a = rad E a^2 * ratio E a^2 by
    linear_combination -ratio E a * (ratio_mul he ha)]
  rw [mul_assoc (rad E a^2) (ratio E a^2),mul_div_cancel₀ _ (sq_pos_of_pos hj).ne']
  linear_combination C*H^2*ratio E a*((l*side a)^2+z^2) * (ratio_mul he ha)

theorem Wins.optimal (h : Wins C K H E a B c g D G)
    (he : 0 < E) (he' : E < 1) (ha : a ∈ J 1) :
    ∃ z l, z ≠ 0 ∧ angle E a B c g ^2 + z^2 = 1 ∧
      (angle E a B c g - l*a)^2 + trimmed K H E (ax E a) B c g D G l +
      (z-l*side a)^2 + C*(H^2*E*ratio E a)*((l*side a)^2+z^2) < 0 := by
  obtain ⟨z,hz,hz',hs⟩ := h
  refine ⟨z,speed E a (mixed E a B c g) z,hz,hz',?_⟩
  rw [complete_square he he' ha]
  have ht := mul_lt_mul_of_pos_left hs (mul_pos he (ratio_pos he ha))
  rw [scaled_expense he ha] at ht
  linarith only [ht,velocity_square he he' ha (mixed E a B c g) z]

end Profile

end RobustWave
