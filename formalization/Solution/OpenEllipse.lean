module

public import Solution.CloseClearance

/-! Openness of the strict angular comparison with both signs of the transverse direction. -/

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


private theorem open_direction (hb : Tendsto b' m₀ (𝓝 b)) (hz : z ≠ 0) (he : b^2+z^2=1) :
    ∃ f : ι → ℝ, Tendsto f m₀ (𝓝 z) ∧ ∀ᶠ i in m₀, f i ≠ 0 ∧ b' i^2 + f i^2 = 1 := by
  let f := fun i ↦ √(1-b' i^2)
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (hb.pow 2)
  rw [show 1-b^2=z^2 by linarith] at ht
  have ht' : Tendsto f m₀ (𝓝 |z|) := by simpa [f,sqrt_sq_eq_abs] using ht.sqrt
  have hf : ∀ᶠ i in m₀, f i ≠ 0 ∧ b' i^2+f i^2=1 := by
    filter_upwards [ht.eventually (lt_mem_nhds (sq_pos_of_ne_zero hz))] with i hi
    exact ⟨(sqrt_pos.mpr hi).ne',by unfold f; rw [Real.sq_sqrt (le_of_lt hi)]; ring⟩
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at ht'
    exact ⟨f,ht',hf⟩
  rw [abs_of_nonpos h] at ht'
  exact ⟨fun i ↦ -f i,by simpa using ht'.neg,hf.mono
    fun _ hi ↦ ⟨neg_ne_zero.mpr hi.1,by rw [neg_sq]; exact hi.2⟩⟩

theorem Wins.stable (hw : Wins C K H E a B c g D G) (he : 0 < E) (ha : a ∈ J 1)
    (hH : Tendsto H' m₀ (𝓝 H)) (hE : Tendsto E' m₀ (𝓝 E)) (ha' : Tendsto a' m₀ (𝓝 a))
    (hB : Tendsto B' m₀ (𝓝 B)) (hc : Tendsto c' m₀ (𝓝 c)) (hg : Tendsto g' m₀ (𝓝 g))
    (hD : Tendsto D' m₀ (𝓝 D)) (hG : Tendsto G' m₀ (𝓝 G)) :
    ∀ᶠ i in m₀, Wins C K (H' i) (E' i) (a' i) (B' i) (c' i) (g' i) (D' i) (G' i) := by
  have hn := rad_pos he ha
  have hj := ratio_pos he ha
  obtain ⟨z,hz,heq,hi⟩ := hw
  obtain ⟨f,hf,hf'⟩ := open_direction (angle_lim hE ha' hB hc hg hn) hz heq
  have hs := mixed_lim hE ha' hB hc hg hn
  have hq := ax_lim hE ha' hn
  have hj' := ratio_lim hE ha' hn
  have hu := side_lim ha'
  have hl := (((rad_lim hE ha').pow 2).mul hs).add
    (((tendsto_const_nhds (x:=(1:ℝ))).sub hE).mul hu |>.mul hf)
  have hv := (((tendsto_const_nhds (x:=(1:ℝ))).sub (ha'.pow 2)).mul
    (principal_lim K hH hq hB)).add ((hH.div hj' hj.ne').mul
      (((hq.pow 2).mul hG).add (hq.mul hD)))
  filter_upwards [hf',(expense_lim C hH hj' hs hl hu hf hj).eventually_lt hv hi]
    with i h h'
  exact ⟨_,h.1,h.2,h'⟩

end Profile

end RobustWave
