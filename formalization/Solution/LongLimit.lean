module

public import Solution.LongCancellation

/-! The singular zero-width limit of the increasing comparison, including simultaneous vanishing of the angle. -/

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


def longSpeed (E a n q j B Z : ℝ) :=
  n^2 * (q * ((1-E)*1 - (1+n^2)*j*B)) + (1-E)*(1-a^2)*Z

theorem singular_limit (hn : n^2 = a^2) (h₁ : q*n = a) (h₂ : j*n^2 = 0)
    (hq : 0 ≤ q) (B : ℝ) :
    longSpeed 0 a n q j B 1 = 1 ∧ longCost a n q j B 1 = 1/(1+q) + q*B := by
  rcases mul_eq_zero.mp h₂ with rfl|hz
  · have hs : (q^2-1)*n^2 = 0 := by
      rw [sub_mul,←mul_pow,h₁,hn,one_mul,sub_self]
    rcases mul_eq_zero.mp hs with hh|hh
    · have he : q = 1 := by nlinarith only [hh,hq]
      subst q
      rw [longSpeed,longCost,factor,hn]
      constructor <;> ring
    · rw [longSpeed,longCost,←hn,hh]
      constructor <;> ring
  rw [longSpeed,longCost,←hn,hz]
  constructor <;> ring

theorem long_strict (hk : 4*C < K^2) (hh : 0 < H) (hl : 4 < K*H) (hq : q ∈ Icc (0:ℝ) 1) :
    (1/(1+q)+q*(H*K-1))^2 + C*H^2*(1^2+1^2) < principal K H q (H*K-1) := by
  have hp : 0 < 1+q := add_pos_of_pos_of_nonneg zero_lt_one hq.1
  have hx : 1/(1+q) ≤ 1 := (div_le_one hp).mpr (by linarith [hq.1])
  have hb : 0 < H*K-1 := by linarith
  have ht := mul_le_of_le_one_left hb.le hq.2
  have hn := mul_nonneg hq.1 hb.le
  have he := pow_le_pow_left₀ (add_nonneg (one_div_pos.mpr hp).le hn)
    (add_le_add_left hx (q*(H*K-1))) 2
  have hc := mul_lt_mul_of_pos_right hk (sq_pos_of_pos hh)
  rw [principal]
  nlinarith only [he,hc,ht,hl,mul_pos (show 0 < K*H by linarith) (sub_pos.mpr hl)]

theorem longSq_lim (hE : Tendsto E' m₀ (𝓝 E)) (ha : Tendsto a' m₀ (𝓝 a))
    (hb : Tendsto B' m₀ (𝓝 B)) (hn : 0 < rad E a) :
    Tendsto (fun i ↦ longSq (E' i) (a' i) (B' i)) m₀ (𝓝 (longSq E a B)) :=
  tendsto_const_nhds.sub (hE.mul
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hb)).add
      (((tendsto_const_nhds.sub (ha.pow 2)).mul (ratio_lim hE ha hn)).mul (hb.pow 2))))

theorem longCost_lim (hn : Tendsto n' m₀ (𝓝 n)) (ha : Tendsto a' m₀ (𝓝 a))
    (hq : Tendsto q' m₀ (𝓝 q)) (hj : Tendsto j' m₀ (𝓝 j)) (hb : Tendsto B' m₀ (𝓝 B))
    (hz : Tendsto Z' m₀ (𝓝 1)) (hp : 0 ≤ q) :
    Tendsto (fun i ↦ longCost (a' i) (n' i) (q' i) (j' i) (B' i) (Z' i)) m₀
      (𝓝 (longCost a n q j B 1)) := by
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)
  have hf : Tendsto (fun i ↦ factor (a' i) (j' i) (B' i)) m₀ (𝓝 (factor a j B)) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hb)).add ((hu.mul hj).mul (hb.pow 2))
  exact (((hu.div (tendsto_const_nhds.add hq) (by linarith)).add (hq.mul (hn.pow 2))).add
    ((hq.mul (tendsto_const_nhds.add (hn.pow 2))).mul hb)).sub
    (((hn.pow 2).mul hf).div (tendsto_const_nhds.add hz) (by norm_num))

end Profile

end RobustWave
