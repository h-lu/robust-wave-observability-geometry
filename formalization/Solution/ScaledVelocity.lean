module

public import Solution.NormalizeEllipse

/-! Normalized velocity and gain on the full interval of angles at positive perturbation. -/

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


def amount (a e D : ℝ) := √(1-a^2+e*D)
def fraction (a e D : ℝ) := side a / amount a e D
def transverseSq (k Z b b₀ d D : ℝ) := k^2*Z^2 + (1-k^2)*(-(b+b₀)*d/D)
def transfer (q T G D : ℝ) := (q^2*G + q*T)/D

theorem amount_pos (ha : a ∈ J 1) (he : 0 < e) (hd : 0 < D) : 0 < amount a e D :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (le_sq_one ha)) (mul_pos he hd))

theorem fraction_mul (ha : a ∈ J 1) (he : 0 < e) (hd : 0 < D) :
    amount a e D * fraction a e D = side a :=
  mul_div_cancel₀ _ (amount_pos ha he hd).ne'

theorem fraction_sq (ha : a ∈ J 1) (he : 0 < e) (hd : 0 < D) :
    amount a e D^2*fraction a e D^2 = 1-a^2 ∧
    amount a e D^2*(1-fraction a e D^2) = e*D := by
  have hh := congrArg (fun x : ℝ ↦ x^2) (fraction_mul ha he hd)
  rw [mul_pow,side_sq ha] at hh
  refine ⟨hh,?_⟩
  rw [mul_sub,hh,amount,Real.sq_sqrt (Real.sqrt_pos.mp (amount_pos ha he hd)).le]
  ring

theorem fraction_mem (ha : a ∈ J 1) (he : 0 < e) (hd : 0 < D) :
    fraction a e D ∈ Icc (0:ℝ) 1 := by
  have hp := amount_pos ha he hd
  refine ⟨div_nonneg (sqrt_nonneg _) hp.le,(div_le_one hp).mpr ?_⟩
  exact sqrt_le_sqrt (le_add_of_nonneg_right (mul_pos he hd).le)

variable {b₀ : ℝ}

theorem wins_scaled (ha : a ∈ J 1) (he : 0 < e) (hd : 0 < D)
    (hb : b₀^2+(1-a^2)*Z^2 = 1) (hb' : angle E a B c g = b₀+e*d)
    (hk : k = fraction a e D) (hm : m = amount a e D)
    (hz : z^2 = transverseSq k Z (angle E a B c g) b₀ d D) (hz' : 0 < z)
    (hi : expense C H (ratio E a) (mixed E a B c g) (speed E a (mixed E a B c g) (m*z)) k z <
      k^2*principal K H (ax E a) B + A*((1-k^2)*(H/ratio E a))*transfer (ax E a) T G D) :
    Wins C K H E a B c g (e*A*T) (e*A*G) := by
  subst k m
  obtain ⟨h₁,h₂⟩ := fraction_sq ha he hd
  have hp := amount_pos ha he hd
  refine ⟨_,(mul_pos hp hz').ne',angle_scaled hd h₁ h₂ hz hb hb',?_⟩
  rw [gain_scaled hd h₁ h₂]
  have hv := mul_lt_mul_of_pos_left hi (sq_pos_of_pos hp)
  rwa [←expense_scaled,fraction_mul ha he hd] at hv

theorem angle_move (E a B c g e u v : ℝ) :
    angle E a (B-e*v) (c+e*u) (g+e*v) = angle E a B c g + e*angle E a (-v) u v := by
  unfold angle
  ring

end Profile

end RobustWave
