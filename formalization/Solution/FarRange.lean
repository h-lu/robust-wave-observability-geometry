module

public import Solution.LongStrong

/-! Width, height, and strict monotonicity data for a prescribed longer input interval. -/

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


variable {η : ℝ}
structure FarAt (P : Axes) (C b₁ η s : ℝ) : Prop extends P.Valid C s where
  center : P.f s = 0
  fixed : P.c s = 0
  high : P.H s < b₁
  short : P.w s < η
  growth : 0 < P.L s
  rising : P.H s*P.L s * P.E s < P.g s

def SmallWidth (b t K r η : ℝ) := ∀ s ∈ Icc (-b) (t+b),
  r*exp (K*s) < s+2*b ∧ r*exp (K*s) < η ∧ (s+2*b)*K * longE b K r s < 1

theorem small_width (t K : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), SmallWidth b t K r η := by
  unfold SmallWidth
  apply uniform isCompact_Icc
  intro μ hm f s hs _ hf
  have hr : Tendsto id μ (𝓝 (0:ℝ)) := tendsto_id.mono_left (hm.trans nhdsWithin_le_nhds)
  have hh := hf.add (tendsto_const_nhds (x:=2*b))
  have hw := hr.mul (Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=K)).mul hf))
  rw [zero_mul] at hw
  have hp := longH_pos hb hs.1
  have he := ((hh.mul (tendsto_const_nhds (x:=K))).mul (longE_lim K hr hf hp))
  rw [show longE b K 0 s = 0 by simp [longE],mul_zero] at he
  exact (hw.eventually_lt hh hp).and ((hw.eventually (gt_mem_nhds hη)).and
    (he.eventually (gt_mem_nhds zero_lt_one)))

variable {b₁ : ℝ}
theorem far_range (hb : 0 < b) (hk : 0 < K) (hr : 0 < r) (hb' : t+3*b < b₁)
    (h : farBase C b t K r) (hA : farPrepared C b t K r A) (hw : SmallWidth b t K r η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (-b) (t+b), (far b K r A e).FarAt C b₁ η s := by
  apply uniform isCompact_Icc
  intro μ hm f s hs hf ht
  have he : Tendsto id μ (𝓝 (0:ℝ)) := tendsto_id.mono_left (hm.trans nhdsWithin_le_nhds)
  have hH := far_H_lim b K r A he ht
  have hp := longH_pos hb hs.1
  have hE := far_E_lim K r A he ht hp
  have hg := (tendsto_const_nhds (x:=(1:ℝ))).add (he.mul
    (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=-A)).mul ht)).neg)
  rw [zero_mul,add_zero] at hg
  have hw' := (tendsto_const_nhds (x:=r)).mul (Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=K)).mul ht))
  have hi := ((hH.mul (tendsto_const_nhds (x:=K))).mul hE).eventually_lt hg (hw _ hs).2.2
  have ht' : s+2*b < b₁ := by linarith [hs.2]
  filter_upwards [hf,(far_strong hb hr h hA).filter_mono hm,hw'.eventually_lt hH (hw _ hs).1,
    hH.eventually (gt_mem_nhds ht'),hi] with e hfe hse hne hhe hie
  exact ⟨⟨mul_pos hr (exp_pos _),hne,hse _ hfe⟩,rfl,rfl,hhe,(hw _ hfe).2.1,hk,hie⟩

end Axes

end Profile

end RobustWave
