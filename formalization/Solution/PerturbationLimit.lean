module

public import Solution.ScaledVelocity

/-! Strict angular and cost inequalities at every limiting normalized angle, including both longitudinal endpoints. -/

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


def Tip (E a B c g u v T G D : ℝ) := a^2 = 1 →
  -angle E a B c g * angle E a (-v) u v = D ∧ (ax E a)^2*G + ax E a*T = D

theorem fraction_limit [m₀.NeBot] (ha : Tendsto a' m₀ (𝓝 a)) (he : Tendsto e' m₀ (𝓝 0))
    (hd : Tendsto D' m₀ (𝓝 D)) (hk : Tendsto (fun i ↦ fraction (a' i) (e' i) (D' i)) m₀ (𝓝 k))
    (hm : ∀ᶠ i in m₀, a' i ∈ J 1) (hp : ∀ᶠ i in m₀, 0 < e' i)
    (hd' : 0 < D) (hak : a ∈ J 1) (hkk : k ∈ Icc (0:ℝ) 1) : k = 1 ∨ a^2 = 1 := by
  have ht : Tendsto (fun i ↦ amount (a' i) (e' i) (D' i)) m₀ (𝓝 (side a)) := by
    simpa only [amount,side,zero_mul,add_zero] using
      (((tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)).add (he.mul hd)).sqrt
  have hi : side a ^ 2*(1-k^2) = 0 * D := by
    apply tendsto_nhds_unique ((ht.pow 2).mul (tendsto_const_nhds.sub (hk.pow 2)))
    apply (he.mul hd).congr'
    filter_upwards [hm,hp,hd.eventually (lt_mem_nhds hd')] with i hi hi' hi''
    exact (fraction_sq hi hi' hi'').2.symm
  rw [side_sq hak,zero_mul,mul_eq_zero] at hi
  exact hi.elim (fun h ↦ Or.inr (sub_eq_zero.mp h).symm) (fun h ↦ Or.inl (by nlinarith [hkk.1]))

theorem mix_limit (hz : 0 < Z) (hk : k ∈ Icc (0:ℝ) 1) (hd : 0 < D)
    (ha : a ∈ J 1) (ht : Tip E a B c g u v T G D) (he : k = 1 ∨ a^2 = 1) :
    let b := angle E a B c g
    let d := angle E a (-v) u v
    let y := transverseSq k Z b b d D
    0 < y ∧ √y = mixZ k Z ∧
    speed E a S (side a * √y) = fullSpeed E a S Z ∧
      A*((1-k^2)*(H/ratio E a))*transfer (ax E a) T G D = A*((1-k^2)*(H/ratio E a)) := by
  dsimp only
  have hy : transverseSq k Z (angle E a B c g) (angle E a B c g) (angle E a (-v) u v) D =
      k^2*Z^2 + (1-k^2)*2 := by
    rcases he with rfl|hna
    · simp [transverseSq]
    have heq := (ht hna).1
    have h₁ : -(angle E a B c g + angle E a B c g)*angle E a (-v) u v / D = 2 := by
      rw [div_eq_iff hd.ne']
      linarith
    rw [transverseSq,h₁]
  have hp := mixZ_pos hk hz
  rw [hy]
  refine ⟨sqrt_pos.mp hp,rfl,?_,?_⟩
  · rcases he with rfl|hna
    · rw [speed,fullSpeed,show (√((1:ℝ)^2*Z^2+(1-1^2)*2)) = Z by simp [Real.sqrt_sq hz.le],
        ←side_sq ha]
      ring
    simp [speed,side,fullSpeed,hna]
  rcases he with rfl|hna
  · simp
  rw [transfer,(ht hna).2,div_self hd.ne',mul_one]

end Profile

end RobustWave
