module

public import Solution.LongFamily

/-! A strictly increasing radius profile with the optimal signed choice on the negative half of the angular interval. -/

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

namespace Axes
variable {P : Axes}


theorem far_tip (a E B s : ℝ) :
    Tip E a B 0 1 0 (-exp s) 0 (exp s) (exp s) := by
  intro ha
  have hn : rad E a = 1 := by simp [rad,ha]
  simp [angle,ax,ha,hn]

theorem far_H_lim (b K r A : ℝ) (he : Tendsto e' m₀ (𝓝 0)) (hs : Tendsto s' m₀ (𝓝 s)) :
    Tendsto (fun i ↦ (far b K r A (e' i)).H (s' i)) m₀ (𝓝 (s+2*b)) := by
  have hf : Continuous (fun s ↦ exp (-A*s)/A) := by fun_prop
  have hl := (hs.add (tendsto_const_nhds (x:=2*b))).add
    (he.mul (hf.continuousAt.tendsto.comp hs))
  rw [zero_mul,add_zero] at hl
  exact hl

theorem far_E_lim (K r A : ℝ) (he : Tendsto e' m₀ (𝓝 0)) (hs : Tendsto s' m₀ (𝓝 s))
    (hp : 0 < s+2*b) :
    Tendsto (fun i ↦ (far b K r A (e' i)).E (s' i)) m₀ (𝓝 (longE b K r s)) :=
  ((tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul hs))).div (far_H_lim b K r A he hs) hp.ne').pow 2

theorem far_strong (hb : 0 < b) (hr : 0 < r) (h : farBase C b t K r) (hA : farPrepared C b t K r A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-b) (t+b), (far b K r A e).strong C s := by
  apply uniform isCompact_Icc
  intro μ hm f s hs _ hf
  let P := fun e ↦ far b K r A e
  have hpos : ∀ᶠ e in μ, ∀ a ∈ Icc (0:ℝ) 1, Wins C K ((P e).H (f e)) ((P e).E (f e)) a
      ((P e).B (f e)) 0 ((P e).g (f e)) 0 ((P e).G (f e)) := by
    apply uniform isCompact_Icc
    intro μ' hm' y a ha hy ha'
    have hu := hm'.trans hm
    have he : Tendsto id μ' (𝓝 (0:ℝ)) := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
    have hp : ∀ᶠ i : ℝ in μ', 0 < id i := hu self_mem_nhdsWithin
    have ht := hf.mono_left hm'
    have hE := far_E_lim K r A he ht (longH_pos hb hs.1)
    have hH := far_H_lim b K r A he ht
    have hB := (hH.mul (tendsto_const_nhds (x:=K))).sub (tendsto_const_nhds (x:=(1:ℝ)))
    have hx := Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=-A)).mul ht)
    have ha₀ : a ∈ J 1 := ⟨by linarith [ha.1],ha.2⟩
    have hy' : ∀ᶠ i in μ', y i ∈ J 1 := hy.mono fun _ hi ↦ ⟨by linarith [hi.1],hi.2⟩
    have hE₀ := longE_pos K hb hr hs.1
    have hz := longSq_lim hE ha' hB (rad_pos hE₀ ha₀)
    have hZ := (h s hs a ha).1
    have heq := ((hE.eventually (lt_mem_nhds hE₀)).and
      (hy'.and (hz.eventually (lt_mem_nhds (sqrt_pos.mp hZ))))).mono
        fun _ hi ↦ long_angle hi.1 hi.2.1 hi.2.2
    have hw := wins_eventually he hp hH hE ha' hB hz.sqrt tendsto_const_nhds hx.neg
      tendsto_const_nhds hx hx (exp_pos _) hE₀ ha₀ hy' hZ heq
      (far_tip _ _ _ _) (hA s hs a ha)
    filter_upwards [hw] with e hwe
    simpa only [P,far,Axes.B,Function.comp_apply,id_eq,mul_zero,zero_add,←sub_add_eq_sub_sub] using hwe
  filter_upwards [hpos] with e hei
  intro a ha
  rcases le_total 0 a with hn|hn
  · exact hei a ⟨hn,ha.2⟩
  have h₁ := (hei (-a) ⟨neg_nonneg.mpr hn,neg_le.mp ha.1⟩).flip
  rw [neg_neg] at h₁
  exact h₁

end Axes

end Profile

end RobustWave
