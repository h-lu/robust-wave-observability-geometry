module

public import Solution.CloseFamily

/-! The close-time profile satisfies the strict angular inequality on the whole original interval. -/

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


theorem hcosh (s : ℝ) : |sinh s| < cosh s := by
  rw [Real.abs_sinh,←Real.cosh_abs s]
  exact Real.sinh_lt_cosh _

theorem near_tip (h : a ∈ J 1) (s E B : ℝ) :
    0 < cosh s-a*sinh s ∧ Tip E a B 1 0 (-cosh s) (sinh s) (-sinh s) (cosh s)
      (cosh s-a*sinh s) := by
  constructor
  · apply sub_pos.mpr
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr h)).trans_lt (hcosh _)
  intro ha
  have hn : rad E a = 1 := by simp [rad,ha]
  simp only [angle,ax,hn,ha,sub_self,zero_mul,mul_one,mul_zero,add_zero,div_one]
  constructor
  · linear_combination cosh s * ha
  ring

theorem near_H_lim (b K r A : ℝ) (he : Tendsto e' m₀ (𝓝 0)) (hs : Tendsto s' m₀ (𝓝 s)) :
    Tendsto (fun i ↦ (near b K r A (e' i)).H (s' i)) m₀ (𝓝 (height b K r)) := by
  let f := fun s ↦ (cosh (A*s)-cosh (A*b)+sinh (A*b)/4)/A
  have hf : Continuous f := by unfold f; fun_prop
  have hl := (tendsto_const_nhds (x:=height b K r)).add
    (he.mul (hf.continuousAt.tendsto.comp hs))
  rw [zero_mul,add_zero] at hl
  exact hl

theorem near_E_lim (b K A : ℝ) (hr : 0 < r) (he : Tendsto e' m₀ (𝓝 0))
    (hs : Tendsto s' m₀ (𝓝 s)) :
    Tendsto (fun i ↦ (near b K r A (e' i)).E (s' i)) m₀ (𝓝 (closeE b K s)) := by
  have hw : Continuous (fun t ↦ r*cosh (K*t)) := by fun_prop
  have hl := (((hw.continuousAt.tendsto.comp hs).div (near_H_lim b K r A he hs)
    (height_pos _ _ hr).ne').pow 2)
  unfold height at hl
  rw [mul_div_mul_left _ _ hr.ne'] at hl
  exact hl

theorem near_strong (hr : 0 < r) (h : nearBase C b K r) (hA : nearPrepared C b K r A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ J b, (near b K r A e).strong C s := by
  apply uniform isCompact_Icc
  intro μ hm f s hs _ hf
  unfold strong
  apply uniform isCompact_Icc
  intro μ' hm' y a ha hy ha'
  have hu := hm'.trans hm
  have he : Tendsto id μ' (𝓝 (0:ℝ)) := tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
  have hp : ∀ᶠ i : ℝ in μ', 0 < id i := hu self_mem_nhdsWithin
  have ht := hf.mono_left hm'
  have hE := near_E_lim b K A hr he ht
  have hH := near_H_lim b K r A he ht
  have hB := hH.mul ((closeL_cont K).continuousAt.tendsto.comp ht)
  have hc := Real.continuous_cosh.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=A)).mul ht)
  have hsi := Real.continuous_sinh.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=A)).mul ht)
  have hD := hc.sub (ha'.mul hsi)
  have hE₀ := closeE_pos b K s
  obtain ⟨hd,hT⟩ := near_tip ha (A*s) (closeE b K s) (closeB b K r s)
  have hz := closeSq_lim hE ha' hB (rad_pos hE₀ ha)
  have hZ := (h s hs a ha).1
  have heq := ((hE.eventually (lt_mem_nhds hE₀)).and
    (hy.and (hz.eventually (lt_mem_nhds (sqrt_pos.mp hZ))))).mono
      fun _ hi ↦ close_angle hi.1 hi.2.1 hi.2.2
  have hw := wins_eventually he hp hH hE ha' hB hz.sqrt hc.neg hsi hsi.neg hc hD hd
    hE₀ ha hy hZ heq hT (hA s hs a ha)
  filter_upwards [hw] with e hwe
  simpa only [near,Axes.B,zero_add,Function.comp_apply,closeL,id_eq] using hwe

end Axes

end Profile

end RobustWave
