module

public import Solution.OptimalSpeed

/-! Implicit first and second derivative identities for the squared time coefficient. -/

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


def q₁ (H E B : ℝ) := 2*E*B/(H*(1-E)^2)
def q₂ (K H E B g G : ℝ) := 2*E/(H^2*(1-E)^2) *
  ((1+3*E)/(1-E)*B^2 + (K*H)^2 - 2*B*g - H*G)

theorem q_first (hh : 0 < H) (he : E < 1) (hw : w^2 = H^2*E) (g L : ℝ) :
    q₁ H E (H*L-g)*(H^2-w^2) + E/(1-E)*(2*H*g-2*w*(w*L)) = 2*w*(w*L) := by
  have hi := (sub_pos.mpr he).ne'
  rw [show 2*w*(w*L) = 2*(H^2*E)*L by linear_combination 2*L*hw,q₁,hw]
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem q_second (hh : 0 < H) (he : E < 1) (hw : w^2 = H^2*E) (g G L K : ℝ) :
    q₂ K H E (H*L-g) g G*(H^2-w^2) + 2*q₁ H E (H*L-g)*(2*H*g-2*w*(w*L)) +
    E/(1-E)*(2*g^2+2*H*G-(2*(w*L)^2+2*w*(w*K^2))) = 2*(w*L)^2+2*w*(w*K^2) := by
  have hi := (sub_pos.mpr he).ne'
  rw [show 2*w*(w*L) = 2*(H^2*E)*L by linear_combination 2*L*hw,
    show 2*(w*L)^2+2*w*(w*K^2) = 2*(H^2*E)*(L^2+K^2) by
      linear_combination 2*(L^2+K^2)*hw,q₁,q₂,hw]
  field_simp
  ring

theorem Valid.width (h : P.Valid C s) : P.w s^2 = P.H s^2*P.E s := by
  rw [E,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos h.Hpos).ne']

theorem Valid.gap (h : P.Valid C s) : 0 < P.H s^2 - P.w s^2 := by
  rw [h.width,←mul_one (P.H s^2),mul_assoc,one_mul,←mul_sub]
  exact mul_pos (sq_pos_of_pos h.Hpos) (sub_pos.mpr h.Elt)

theorem Valid.qpos (h : P.Valid C s) : 0 < P.Q s := div_pos h.Epos (sub_pos.mpr h.Elt)

theorem q_value (hh : 0 < P.H s) (he : P.E s < 1) :
    P.Q s * (P.H s^2-P.w s^2) = P.w s^2 := by
  have hw : P.w s^2 = P.H s^2*P.E s := by
    rw [E,div_pow,mul_div_cancel₀ _ (sq_pos_of_pos hh).ne']
  rw [Q,hw]
  have hn := (sub_pos.mpr he).ne'
  field_simp

end Axes

end Profile

end RobustWave
