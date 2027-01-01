module

public import Solution.PerturbationLimit

/-! A uniform longitudinal perturbation gives the full signed comparison for the time ellipse. -/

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


variable {T' : ι → ℝ}

set_option maxHeartbeats 800000 in
theorem wins_eventually (he : Tendsto e' μ (𝓝 0)) (hp : ∀ᶠ i in μ, 0 < e' i)
    (hh : Tendsto H' μ (𝓝 H)) (hE : Tendsto E' μ (𝓝 E)) (ha : Tendsto a' μ (𝓝 a))
    (hB : Tendsto B' μ (𝓝 B)) (hZ : Tendsto Z' μ (𝓝 Z))
    (hu : Tendsto u' μ (𝓝 u)) (hv : Tendsto v' μ (𝓝 v))
    (hT : Tendsto T' μ (𝓝 T)) (hG : Tendsto G' μ (𝓝 G))
    (hd : Tendsto D' μ (𝓝 D)) (hd' : 0 < D)
    (hE' : 0 < E) (ha' : a ∈ J 1) (ha₁ : ∀ᶠ i in μ, a' i ∈ J 1)
    (hz : 0 < Z) (hb : ∀ᶠ i in μ, angle (E' i) (a' i) (B' i) c g ^2 +
      (1-a' i^2)*Z' i^2 = 1)
    (ht : Tip E a B c g u v T G D) (hr : Ready C K A H E a B c g Z) :
    ∀ᶠ i in μ, Wins C K (H' i) (E' i) (a' i) (B' i-e' i*v' i) (c+e' i*u' i)
      (g+e' i*v' i) (e' i*A*T' i) (e' i*A*G' i) := by
  have h₀ := hd.eventually (lt_mem_nhds hd')
  let k' := fun i ↦ fraction (a' i) (e' i) (D' i)
  have hk₀ : ∀ᶠ i in μ, k' i ∈ Icc (0:ℝ) 1 :=
    (ha₁.and (hp.and h₀)).mono fun _ h ↦ fraction_mem h.1 h.2.1 h.2.2
  obtain ⟨k,hk,hk'⟩ := Game.compact_limit isCompact_Icc hk₀
  have hf := fraction_limit ha he hd hk' ha₁ hp hd' ha' hk
  have hn := rad_pos hE' ha'
  have hj := ratio_pos hE' ha'
  have hc : Tendsto (fun i ↦ c+e' i*u' i) μ (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).add (he.mul hu)
  have hg : Tendsto (fun i ↦ g+e' i*v' i) μ (𝓝 g) := by
    simpa using (tendsto_const_nhds (x:=g)).add (he.mul hv)
  have hB' : Tendsto (fun i ↦ B' i-e' i*v' i) μ (𝓝 B) := by simpa using hB.sub (he.mul hv)
  have hb₀ := angle_lim hE ha hB (tendsto_const_nhds (x:=c)) (tendsto_const_nhds (x:=g)) hn
  have hb₁ := angle_lim hE ha hB' hc hg hn
  have hd₁ := angle_lim hE ha hv.neg hu hv hn
  have hs := mixed_lim hE ha hB' hc hg hn
  have hg₁ := ax_lim hE ha hn
  have hj₁ := ratio_lim hE ha hn
  have htr := ((((hg₁.pow 2).mul hG).add (hg₁.mul hT))).div hd hd'.ne'
  have hr₁ := ((hk'.pow 2).mul (principal_lim K hh hg₁ hB')).add
    (((tendsto_const_nhds (x:=A)).mul (((tendsto_const_nhds (x:=(1:ℝ))).sub
      (hk'.pow 2)).mul (hh.div hj₁ hj.ne'))).mul htr)
  obtain ⟨hy,hy',hsp,hT'⟩ := mix_limit (H:=H) (A:=A) (S:=mixed E a B c g) hz hk hd' ha' ht hf
  have hsq := ((hk'.pow 2).mul (hZ.pow 2)).add (((tendsto_const_nhds (x:=(1:ℝ))).sub
    (hk'.pow 2)).mul (((hb₁.add hb₀).neg.mul hd₁).div hd hd'.ne'))
  have hm : Tendsto (fun i ↦ amount (a' i) (e' i) (D' i)) μ (𝓝 (side a)) := by
    simpa [amount,side] using (((tendsto_const_nhds (x:=(1:ℝ))).sub (ha.pow 2)).add (he.mul hd)).sqrt
  have hl := (((rad_lim hE ha).pow 2).mul hs).add
    ((((tendsto_const_nhds (x:=(1:ℝ))).sub hE).mul (side_lim ha)).mul (hm.mul hsq.sqrt))
  have hlt := (expense_lim C hh hj₁ hs hl hk' hsq.sqrt hj).eventually_lt hr₁
  have hi := hr k hk
  rw [←hy',←hsp,←hT'] at hi
  filter_upwards [ha₁,hp,h₀,hb,hsq.eventually (lt_mem_nhds hy),hlt hi] with i hai hpi hdi hbi hzi hli
  exact wins_scaled hai hpi hdi hbi (angle_move _ _ _ _ _ _ _ _) rfl rfl
    (Real.sq_sqrt (le_of_lt hzi)) (Real.sqrt_pos.mpr hzi) hli

end Profile

end RobustWave
