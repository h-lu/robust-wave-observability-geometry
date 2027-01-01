module

public import Solution.AlignedDirection
public import Solution.Jets

/-! Dimensionless slopes for the time ellipse, with an exact scalar condition for the relative velocity estimate. -/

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


def rad (E a : ℝ) := √(a^2 + (1-a^2)*E)
def ratio (E a : ℝ) := E / rad E a ^ 2
def ax (E a : ℝ) := a / rad E a
def side (a : ℝ) := √(1-a^2)

def angle (E a B c g : ℝ) := a*c + rad E a*g + (1-a^2)*(E/rad E a)*B
def mixed (E a B c g : ℝ) :=
  c + ax E a * ((1-E)*g - (1+rad E a^2)*ratio E a*B)

def speed (E a S z : ℝ) := rad E a^2*S + (1-E)*side a*z

def expense (C H j S l u z : ℝ) :=
  ((z-u*S)/j)^2 + C*H^2*((l*u)^2+z^2)
def principal (K H q B : ℝ) := (K*H)^2+(q*B)^2
def gain (K H E a B D G : ℝ) :=
  (1-a^2)*principal K H (ax E a) B + H/ratio E a*((ax E a)^2*G + ax E a*D)

/-- Here c and g are the velocities of the center and long axis, D and G their accelerations. -/
def Wins (C K H E a B c g D G : ℝ) : Prop :=
  ∃ z, z ≠ 0 ∧ angle E a B c g ^2 + z^2 = 1 ∧
    expense C H (ratio E a) (mixed E a B c g) (speed E a (mixed E a B c g) z) (side a) z <
    gain K H E a B D G

theorem le_sq_one (ha : a ∈ J 1) : a^2 ≤ 1 :=
  by nlinarith [ha.1,ha.2]
theorem side_sq (ha : a ∈ J 1) : side a ^2 = 1-a^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (le_sq_one ha))

theorem rad_pos (he : 0 < E) (ha : a ∈ J 1) : 0 < rad E a := by
  apply Real.sqrt_pos.mpr
  rcases (le_sq_one ha).eq_or_lt with hh | hh
  · rw [hh]; norm_num
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sub_pos.mpr hh) he)

theorem rad_sq (he : 0 < E) (ha : a ∈ J 1) :
    rad E a ^ 2 = a^2 + (1-a^2)*E :=
  Real.sq_sqrt (Real.sqrt_pos.mp (rad_pos he ha)).le

theorem ratio_pos (he : 0 < E) (ha : a ∈ J 1) : 0 < ratio E a :=
  div_pos he (sq_pos_of_pos (rad_pos he ha))

theorem ax_sq (he : 0 < E) (ha : a ∈ J 1) :
    ax E a^2 + (1-a^2)*ratio E a = 1 := by
  unfold ax ratio
  rw [div_pow,←mul_div_assoc,←add_div,←rad_sq he ha,div_self (sq_pos_of_pos (rad_pos he ha)).ne']

theorem ax_mul (he : 0 < E) (ha : a ∈ J 1) : ax E a * rad E a = a :=
  div_mul_cancel₀ _ (rad_pos he ha).ne'

theorem ratio_mul (he : 0 < E) (ha : a ∈ J 1) : ratio E a * rad E a ^2 = E :=
  div_mul_cancel₀ _ (sq_pos_of_pos (rad_pos he ha)).ne'

theorem Wins.flip (hw : Wins C K H E a B 0 g 0 G) :
    Wins C K H E (-a) B 0 g 0 G := by
  obtain ⟨z,hz,hz',hi⟩ := hw
  have hm : mixed E (-a) B 0 g = -mixed E a B 0 g := by
    simp [mixed,ax,rad,ratio,neg_div,neg_mul]
  have hs : speed E (-a) (mixed E (-a) B 0 g) (-z) =
      -speed E a (mixed E a B 0 g) z := by
    rw [speed,speed,hm]
    simp only [rad,side,neg_sq]
    ring
  refine ⟨-z,neg_ne_zero.mpr hz,by simpa [angle,rad] using hz',?_⟩
  rw [hs,hm]
  have ht : -z-side a * -mixed E a B 0 g = -(z-side a*mixed E a B 0 g) := by ring
  simp only [expense,show side (-a) = side a by simp [side],ht,neg_div,neg_mul,neg_sq]
  simpa [expense,gain,principal,ratio,ax,rad,neg_div,neg_mul] using hi

end Profile

end RobustWave
