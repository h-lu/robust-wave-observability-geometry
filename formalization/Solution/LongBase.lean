module

public import Solution.LongLimit

/-! Uniform strict estimate for the increasing comparison by compactification of the two axis ratios. -/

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


theorem long_base (hk : 4*C < K^2)
    (hh : Tendsto H' μ (𝓝 H)) (hp : 0 < H) (hl : 4 < K*H)
    (hE : Tendsto E' μ (𝓝 0)) (he : ∀ᶠ i in μ, 0 < E' i)
    (ha : Tendsto a' μ (𝓝 a)) (ha₁ : ∀ᶠ i in μ, a' i ∈ Icc (0:ℝ) 1) :
    ∀ᶠ i in μ, Reference C K (H' i) (E' i) (a' i) (H' i*K-1) 0 1
      (longZ (E' i) (a' i) (H' i*K-1)) := by
  have hJ : ∀ᶠ i in μ, a' i ∈ J 1 := ha₁.mono fun _ hi ↦ ⟨by linarith [hi.1],hi.2⟩
  have hj' : ∀ᶠ i in μ, ratio (E' i) (a' i) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [he,hE.eventually (gt_mem_nhds zero_lt_one),hJ] with i hei hi hi'
    exact ratio_mem hei (le_of_lt hi) hi'
  have hq' : ∀ᶠ i in μ, ax (E' i) (a' i) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [he,ha₁,hJ] with i hei hi hi'
    exact ax_mem hei hi' hi.1
  obtain ⟨j,-,hj⟩ := Game.compact_limit isCompact_Icc hj'
  obtain ⟨q,hq₀,hq⟩ := Game.compact_limit isCompact_Icc hq'
  have hn := rad_lim hE ha
  have h₁ : q * rad 0 a = a := by
    apply tendsto_nhds_unique (hq.mul hn)
    exact ha.congr' ((he.and hJ).mono fun _ hi ↦ (ax_mul hi.1 hi.2).symm)
  have h₂ : j * rad 0 a^2 = 0 := by
    apply tendsto_nhds_unique (hj.mul (hn.pow 2))
    exact hE.congr' ((he.and hJ).mono fun _ hi ↦ (ratio_mul hi.1 hi.2).symm)
  have hb := (hh.mul (tendsto_const_nhds (x:=K))).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu := (tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)
  have hf := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(2:ℝ))).mul hb)).add ((hu.mul hj).mul (hb.pow 2))
  have hz₀ := (tendsto_const_nhds (x:=(1:ℝ))).sub (hE.mul hf)
  rw [zero_mul,sub_zero] at hz₀
  have hz := hz₀.sqrt
  rw [sqrt_one] at hz
  obtain ⟨hS,hL⟩ := singular_limit (by simp [rad,Real.sq_sqrt (sq_nonneg a)]) h₁ h₂ hq₀.1 (H*K-1)
  have hcost := longCost_lim hn ha hq hj hb hz hq₀.1
  rw [hL] at hcost
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub hE
  have hs := ((hn.pow 2).mul (hq.mul ((ht.mul (tendsto_const_nhds (x:=(1:ℝ)))).sub
    ((((tendsto_const_nhds (x:=(1:ℝ))).add (hn.pow 2)).mul hj).mul hb)))).add
    ((ht.mul hu).mul hz)
  unfold longSpeed at hS
  rw [hS] at hs
  have hi := ((hcost.pow 2).add (((tendsto_const_nhds (x:=C)).mul (hh.pow 2)).mul
    ((hs.pow 2).add (hz.pow 2)))).eventually_lt (principal_lim K hh hq hb)
      (long_strict hk hp hl hq₀)
  filter_upwards [he,hJ,ha₁,hz₀.eventually (lt_mem_nhds zero_lt_one),hi] with i hei hai hai' hzi hi'
  refine ⟨sqrt_pos.mpr hzi,long_angle hei hai hzi,?_⟩
  rw [expense,long_difference hei hai hai'.1 hzi,mul_one,fullSpeed,mixed,zero_add]
  exact hi'

end Profile

end RobustWave
