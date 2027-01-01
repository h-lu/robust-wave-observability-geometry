module

public import Solution.EndAllowance

/-! Rescale both transverse lengths at once, retaining the exact angular equation and second derivative. -/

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


def fullSpeed (E a S Z : ℝ) := rad E a^2*S + (1-E)*(1-a^2)*Z

def Reference (C K H E a B c g Z : ℝ) :=
  0 < Z ∧ angle E a B c g ^2 + (1-a^2)*Z^2 = 1 ∧
  expense C H (ratio E a) (mixed E a B c g) (fullSpeed E a (mixed E a B c g) Z) 1 Z <
    principal K H (ax E a) B

def Ready (C K A H E a B c g Z : ℝ) :=
  reserve C A H (ratio E a) (mixed E a B c g) (fullSpeed E a (mixed E a B c g) Z)
    (principal K H (ax E a) B) Z

theorem fullSpeed_lim (he : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a))
    (hs : Tendsto S' m₀ (𝓝 S)) (hz : Tendsto Z' m₀ (𝓝 Z)) :
    Tendsto (fun i ↦ fullSpeed (E' i) (a' i) (S' i) (Z' i)) m₀ (𝓝 (fullSpeed E a S Z)) :=
  (((rad_lim he ha).pow 2).mul hs).add
    (((tendsto_const_nhds.sub he).mul (tendsto_const_nhds.sub (ha.pow 2))).mul hz)

theorem Reference.ready (h : Reference C K H E a B c g Z) (hh : 0 < H) (he : 0 < E)
    (ha : a ∈ J 1) (hz : Tendsto Z' m₀ (𝓝 Z)) (ht : Tendsto A' m₀ atTop)
    (hH : Tendsto H' m₀ (𝓝 H)) (hE : Tendsto E' m₀ (𝓝 E))
    (ha' : Tendsto a' m₀ (𝓝 a)) (hB : Tendsto B' m₀ (𝓝 B)) :
    ∀ᶠ i in m₀, Ready C K (A' i) (H' i) (E' i) (a' i) (B' i) c g (Z' i) := by
  have hn := rad_pos he ha
  have hs := mixed_lim hE ha' hB (tendsto_const_nhds (x:=c)) (tendsto_const_nhds (x:=g)) hn
  exact reserve_eventually ht hH (ratio_lim hE ha' hn) hs (fullSpeed_lim hE ha' hs hz)
    (principal_lim K hH (ax_lim hE ha' hn) hB) hz hh (ratio_pos he ha) h.1 h.2.2

theorem expense_scaled (C H j S l k m z : ℝ) :
    expense C H j S l (m*k) (m*z) = m^2 * expense C H j S l k z := by
  unfold expense
  ring

variable {b₀ : ℝ}

theorem angle_scaled (hd : 0 < D) (h₁ : m^2*k^2 = 1-a^2)
    (h₂ : m^2*(1-k^2) = e*D)
    (hz : z^2 = k^2*Z^2 + (1-k^2)*(-(b+b₀)*d/D))
    (hb : b₀^2+(1-a^2)*Z^2 = 1) (hb' : b = b₀+e*d) :
    b^2+(m*z)^2=1 := by
  rw [mul_pow,hz,mul_add,←mul_assoc,←mul_assoc,h₁,h₂]
  rw [mul_assoc e D, mul_div_cancel₀ _ hd.ne']
  rw [hb']
  linarith

theorem gain_scaled (hd : 0 < D) (h₁ : m^2*k^2 = 1-a^2)
    (h₂ : m^2*(1-k^2) = e*D) (K H E B A T G : ℝ) :
    gain K H E a B (e*A*T) (e*A*G) =
      m^2 * (k^2*principal K H (ax E a) B + A*((1-k^2)*(H/ratio E a))*
        (((ax E a)^2*G + ax E a*T)/D)) := by
  rw [gain, mul_add (m^2),← mul_assoc (m^2) (k^2),h₁,
    show m^2 * (A*((1-k^2)*(H/ratio E a))*(((ax E a)^2*G+ax E a*T)/D)) =
      (m^2*(1-k^2)) * ((ax E a)^2*G+ax E a*T)/D * A * (H/ratio E a) by ring,
    h₂, mul_assoc e D, mul_div_assoc e, mul_div_cancel_left₀ _ hd.ne']
  ring

end Profile

end RobustWave
