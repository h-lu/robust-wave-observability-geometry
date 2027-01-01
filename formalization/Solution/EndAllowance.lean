module

public import Solution.ScalarLimits

/-! Uniform reserve for the longitudinal directions by compactness of the normalized transverse parameter. -/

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


def mixZ (k Z : ℝ) := √(k^2 * Z^2 + (1-k^2)*2)
def reserve (C A H j S l P Z : ℝ) := ∀ k ∈ Icc (0:ℝ) 1,
  expense C H j S l k (mixZ k Z) < k^2*P + A * ((1-k^2)*(H/j))

theorem mixZ_pos (hk : k ∈ Icc (0:ℝ) 1) (hz : 0 < Z) : 0 < mixZ k Z := by
  apply sqrt_pos.mpr
  rcases hk.2.eq_or_lt with rfl|h
  · simpa using sq_pos_of_pos hz
  exact add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (by nlinarith [hk.1]) (by norm_num))

theorem reserve_eventually (ha : Tendsto A' m₀ atTop)
    (hh : Tendsto H' m₀ (𝓝 H)) (hj : Tendsto j' m₀ (𝓝 j))
    (hs : Tendsto S' m₀ (𝓝 S)) (hl : Tendsto l' m₀ (𝓝 l))
    (hp : Tendsto P' m₀ (𝓝 P)) (hz : Tendsto Z' m₀ (𝓝 Z))
    (hh' : 0 < H) (hj' : 0 < j) (hz' : 0 < Z)
    (he : expense C H j S l 1 Z < P) :
    ∀ᶠ i in m₀, reserve C (A' i) (H' i) (j' i) (S' i) (l' i) (P' i) (Z' i) := by
  unfold reserve
  apply uniform isCompact_Icc
  intro μ hm f k hk hf ht
  have hz₁ : Tendsto (fun i ↦ mixZ (f i) (Z' i)) μ (𝓝 (mixZ k Z)) :=
    (((ht.pow 2).mul ((hz.mono_left hm).pow 2)).add
      ((tendsto_const_nhds.sub (ht.pow 2)).mul tendsto_const_nhds)).sqrt
  have hL := expense_lim C (hh.mono_left hm) (hj.mono_left hm) (hs.mono_left hm)
    (hl.mono_left hm) ht hz₁ hj'
  have hD := hL.sub ((ht.pow 2).mul (hp.mono_left hm))
  have hP := ((tendsto_const_nhds (x:=(1:ℝ))).sub (ht.pow 2)).mul
    ((hh.div hj hj'.ne').mono_left hm)
  rcases hk.2.eq_or_lt with rfl|hlt
  · have he' : expense C H j S l 1 (mixZ 1 Z) - 1^2*P < 0 := by
      simpa [mixZ,sqrt_sq hz'.le] using sub_neg.mpr he
    filter_upwards [hD.eventually (gt_mem_nhds he'),hf,(ha.mono_left hm).eventually_ge_atTop 0,
      (hh.mono_left hm).eventually (lt_mem_nhds hh'),(hj.mono_left hm).eventually (lt_mem_nhds hj')]
      with i hi hfi hai hhi hji
    refine (sub_neg.mp hi).trans_le (le_add_of_nonneg_right ?_)
    have ht' : 0 ≤ 1-(f i)^2 := by nlinarith [hfi.1,hfi.2]
    exact mul_nonneg hai (mul_nonneg ht' (div_pos hhi hji).le)
  have hn : 0 < (1-k^2)*(H/j) := mul_pos (by nlinarith [hk.1]) (div_pos hh' hj')
  let R := expense C H j S l k (mixZ k Z) - k^2*P + 1
  filter_upwards [hD.eventually (gt_mem_nhds (show _ < R from lt_add_one _)),
    ((ha.mono_left hm).atTop_mul_pos hn hP).eventually_ge_atTop R] with i hi hi'
  exact (sub_lt_iff_lt_add'.mp (lt_of_lt_of_le hi hi'))

end Profile

end RobustWave
