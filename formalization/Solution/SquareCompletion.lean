module

public import Solution.IncreasingAxes

/-! Completion of the longitudinal and angular squares for the actual squared-distance comparison. -/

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


def trimmed (K H E q B c g D G l : ℝ) :=
  E/(1-E)*((l-c)^2+4*q*B*(l-c)+q^2*(1+3*E)*B^2) +
  E*(q^2*((K*H)^2-2*B*g-H*G) - H*q*D - ((K*H)^2+(B+g)^2))

set_option maxHeartbeats 600000 in
theorem raw_square (f n y q K H B g D G : ℝ) :
    let j := 1-f*q^2
    let E := 1-f
    f*(n*(g+(1-q^2)*B-q*y))^2 +
      n^2*j*(y^2+4*q*B*y+q^2*(1+3*E)*B^2) +
      f*(n^2*j)*(q^2*((K*H)^2-2*B*g-H*G)-H*q*D-((K*H)^2+(B+g)^2)) =
    n^2*(y-q*(f*g-(j+E)*B))^2 -
      f*(n^2*j)*((1-q^2)*principal K H q B + H*(q^2*G + q*D)) := by
  dsimp [principal]
  ring

theorem ratio_formula (he : 0 < E) (ha : a ∈ J 1) : ratio E a = 1-(1-E)*ax E a^2 := by
  have hn := rad_pos he ha
  rw [ratio,ax,div_pow,←mul_div_assoc,eq_sub_iff_add_eq,←add_div,div_eq_iff
    (sq_pos_of_pos hn).ne',rad_sq he ha]
  ring

theorem angle_shift (he : 0 < E) (ha : a ∈ J 1) (B c g l : ℝ) :
    angle E a B c g - l*a =
      rad E a * (g+(1-ax E a^2)*B-ax E a*(l-c)) := by
  have ht : 1-ax E a^2 = (1-a^2)*ratio E a := by linarith [ax_sq he ha]
  rw [angle,ht,ax,ratio]
  have hn := rad_pos he ha
  field_simp
  ring

theorem mix_shift (he : 0 < E) (ha : a ∈ J 1) (B c g l : ℝ) :
    l-mixed E a B c g = (l-c)-ax E a*((1-E)*g-(ratio E a+E)*B) := by
  rw [mixed]
  linear_combination ax E a * B * (ratio_mul he ha)

theorem gain_shift (he : 0 < E) (ha : a ∈ J 1) (B D G H K : ℝ) :
    ratio E a*gain K H E a B D G =
      (1-ax E a^2)*principal K H (ax E a) B + H*(ax E a^2*G+ax E a*D) := by
  rw [gain,mul_add,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ (ratio_pos he ha).ne']
  linear_combination principal K H (ax E a) B * (ax_sq he ha)

end Profile

end RobustWave
