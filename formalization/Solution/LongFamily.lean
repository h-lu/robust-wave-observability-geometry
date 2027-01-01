module

public import Solution.CloseAxes

/-! Uniform reference and rate choices for the increasing profile on a prescribed interval. -/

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


def longE (b K r s : ℝ) := (r*exp (K*s)/(s+2*b))^2
def longB (b K s : ℝ) := (s+2*b)*K-1

theorem longH_pos (hb : 0 < b) (hs : -b ≤ s) : 0 < s+2*b := by linarith

theorem longE_pos (K : ℝ) (hb : 0 < b) (hr : 0 < r) (hs : -b ≤ s) : 0 < longE b K r s :=
  sq_pos_of_pos (div_pos (mul_pos hr (exp_pos _)) (longH_pos hb hs))

def farBase (C b t K r : ℝ) := ∀ s ∈ Icc (-b) (t+b), ∀ a ∈ Icc (0:ℝ) 1,
  Reference C K (s+2*b) (longE b K r s) a (longB b K s) 0 1
    (longZ (longE b K r s) a (longB b K s))

def farPrepared (C b t K r A : ℝ) := ∀ s ∈ Icc (-b) (t+b), ∀ a ∈ Icc (0:ℝ) 1,
  Ready C K A (s+2*b) (longE b K r s) a (longB b K s) 0 1
    (longZ (longE b K r s) a (longB b K s))

theorem longE_lim (K : ℝ) (hr : Tendsto r' m₀ (𝓝 r)) (hs : Tendsto s' m₀ (𝓝 s))
    (hp : 0 < s+2*b) :
    Tendsto (fun i ↦ longE b K (r' i) (s' i)) m₀ (𝓝 (longE b K r s)) :=
  ((hr.mul (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul hs))).div (hs.add tendsto_const_nhds) hp.ne').pow 2

theorem far_base (t : ℝ) (hb : 0 < b) (hk : 0 < K) (hk' : 4*C < K^2) (h₁ : 4 < K*b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), farBase C b t K r := by
  unfold farBase
  apply uniform isCompact_Icc
  intro μ hm f s hs hf ht
  apply uniform isCompact_Icc
  intro μ' hm' y a _ hy ha
  have hu := hm'.trans hm
  have hr : Tendsto id μ' (𝓝 (0:ℝ)) := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hp := longH_pos hb hs.1
  have he := longE_lim K hr (ht.mono_left hm') hp
  rw [show longE b K 0 s = 0 by simp [longE]] at he
  have hE : ∀ᶠ r : ℝ in μ', 0 < longE b K r (f r) := by
    filter_upwards [hu self_mem_nhdsWithin,hf.filter_mono hm'] with r h h'
    exact longE_pos K hb h h'.1
  have hl : 4 < K*(s+2*b) := h₁.trans_le (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hk.le)
  exact long_base hk' ((ht.mono_left hm').add tendsto_const_nhds) hp hl he hE ha hy

theorem far_ready (hb : 0 < b) (hr : 0 < r) (h : farBase C b t K r) :
    ∀ᶠ A in atTop, farPrepared C b t K r A := by
  unfold farPrepared
  apply uniform isCompact_Icc
  intro μ hm f s hs _ hf
  apply uniform isCompact_Icc
  intro μ' hm' y a ha _ hy
  have ht := hf.mono_left hm'
  have hh := longH_pos hb hs.1
  have he := longE_lim K (tendsto_const_nhds (x:=r)) ht hh
  have hE := longE_pos K hb hr hs.1
  have hH := ht.add (tendsto_const_nhds (x:=2*b))
  have hB := (hH.mul (tendsto_const_nhds (x:=K))).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have ha' : a ∈ J 1 := ⟨by linarith [ha.1],ha.2⟩
  exact (h s hs a ha).ready hh hE ha'
    (longSq_lim he hy hB (rad_pos hE ha')).sqrt (tendsto_id.mono_left (hm'.trans hm))
      hH he hy hB

end Axes

end Profile

end RobustWave
