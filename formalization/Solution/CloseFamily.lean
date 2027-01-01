module

public import Solution.AxisDerivatives

/-! Uniform choice of width and longitudinal rate for all times and directions of the close comparison. -/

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


def closeE (b K s : ℝ) := (cosh (K*s)/cosh (K*b))^2
def closeL (K s : ℝ) := K*sinh (K*s)/cosh (K*s)
def height (b K r : ℝ) := r*cosh (K*b)
def closeB (b K r s : ℝ) := height b K r * closeL K s

theorem closeE_pos (b K s : ℝ) : 0 < closeE b K s :=
  sq_pos_of_pos (div_pos (cosh_pos _) (cosh_pos _))

theorem closeE_cont (b K : ℝ) : Continuous (closeE b K) := by unfold closeE; fun_prop

theorem closeL_cont (K : ℝ) : Continuous (closeL K) := by
  unfold closeL
  fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')

theorem height_pos (b K : ℝ) (hr : 0 < r) : 0 < height b K r := mul_pos hr (cosh_pos _)

def nearBase (C b K r : ℝ) := ∀ s ∈ J b, ∀ a ∈ J 1,
  Reference C K (height b K r) (closeE b K s) a (closeB b K r s) 1 0
    (closeZ (closeE b K s) a (closeB b K r s))

def nearPrepared (C b K r A : ℝ) := ∀ s ∈ J b, ∀ a ∈ J 1,
  Ready C K A (height b K r) (closeE b K s) a (closeB b K r s) 1 0
    (closeZ (closeE b K s) a (closeB b K r s))

theorem near_base (b : ℝ) (hk : 2*C < K^2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), nearBase C b K r := by
  unfold nearBase
  apply uniform isCompact_Icc
  intro μ hm f s _ _ hs
  apply uniform isCompact_Icc
  intro μ' hm' g a ha hg ht
  have hu := hm'.trans hm
  have hr : Tendsto (height b K) μ' (𝓝 0) := by
    have h := (tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)).mul
      (tendsto_const_nhds (x:=cosh (K*b)))
    rw [zero_mul] at h
    exact h
  have he := hs.mono_left hm'
  exact close_base hk hr ((show ∀ᶠ r : ℝ in μ', 0 < r from hu self_mem_nhdsWithin).mono
    fun _ hi ↦ height_pos b K hi) ((closeE_cont b K).continuousAt.tendsto.comp he)
      (closeE_pos _ _ _) ht ha hg ((closeL_cont K).continuousAt.tendsto.comp he)

theorem near_ready (hr : 0 < r) (h : nearBase C b K r) :
    ∀ᶠ A in atTop, nearPrepared C b K r A := by
  unfold nearPrepared
  apply uniform isCompact_Icc
  intro μ hm f s hs _ hf
  apply uniform isCompact_Icc
  intro μ' hm' g a ha _ hg
  have ht := hf.mono_left hm'
  have he := (closeE_cont b K).continuousAt.tendsto.comp ht
  have hb := (tendsto_const_nhds (x:=height b K r)).mul ((closeL_cont K).continuousAt.tendsto.comp ht)
  exact (h s hs a ha).ready (height_pos b K hr) (closeE_pos _ _ _) ha
    (closeSq_lim he hg hb (rad_pos (closeE_pos _ _ _) ha)).sqrt
    (tendsto_id.mono_left (hm'.trans hm)) tendsto_const_nhds he hg hb

end Axes

end Profile

end RobustWave
