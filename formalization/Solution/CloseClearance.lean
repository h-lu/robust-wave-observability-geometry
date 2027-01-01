module

public import Solution.CloseStrong

/-! Interior input times for close comparison at either time endpoint, with positive width at the endpoint. -/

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


theorem near_narrow (hb : 0 < b) (hk : 0 < K) (hr : 0 < r) (hA : 0 < A) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ J b, (near b K r A e).w s < (near b K r A e).H s := by
  apply uniform isCompact_Icc
  intro μ hm f s hs hf ht
  have he : Tendsto id μ (𝓝 (0:ℝ)) := tendsto_id.mono_left (hm.trans nhdsWithin_le_nhds)
  have hh := near_H_lim b K r A he ht
  have hs₁ : |s| ≤ b := abs_le.mpr hs
  rcases hs₁.eq_or_lt with heq|hlt
  · have h₁ : cosh (A*s) = cosh (A*b) := by
      rw [←Real.cosh_abs (A*s),abs_mul,abs_of_pos hA,heq]
    have h₂ : 0 < cosh (A*s)-cosh (A*b)+sinh (A*b)/4 := by
      rw [h₁,sub_self,zero_add]
      exact div_pos (sinh_pos_iff.mpr (mul_pos hA hb)) (by norm_num)
    have hc : Continuous (fun t ↦ cosh (A*t)-cosh (A*b)+sinh (A*b)/4) := by fun_prop
    filter_upwards [hf,hm self_mem_nhdsWithin,(hc.continuousAt.tendsto.comp ht).eventually
      (lt_mem_nhds h₂)] with e hi hp hw
    have h₃ : cosh (K*f e) ≤ cosh (K*b) := by
      rw [cosh_le_cosh,abs_mul,abs_mul,abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hi) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left h₃ hr.le).trans_lt
      (lt_add_of_pos_right _ (mul_pos hp (div_pos hw hA)))
  have hw : Continuous (fun t ↦ r*cosh (K*t)) := by fun_prop
  refine (hw.continuousAt.tendsto.comp ht).eventually_lt hh (mul_lt_mul_of_pos_left ?_ hr)
  rw [cosh_lt_cosh,abs_mul,abs_mul,abs_of_pos hb]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr hk.ne')

def upper (P : Axes) (s : ℝ) := P.f s+2*(P.H s-P.w s)

theorem near_upper (hb : 0 < b) (hk : 0 < K) (hr : 0 < r) (hA : 0 < A)
    (he : 0 < e) (hr' : r*K*cosh (K*b) < 1/8) (he' : e*cosh (A*b) < 1/8)
    (hs : s ∈ J b) : (near b K r A e).upper s < b := by
  let P := near b K r A e
  have hp := near_smooth b K r e hA
  have hm : StrictMonoOn P.upper (J b) := by
    have hd (t) : HasDerivAt P.upper (P.c t + 2*(P.g t-P.w t*P.L t)) t :=
      (hp.f₁ t).fun_add (((hp.H₁ t).fun_sub (hp.w₁ t)).const_mul _)
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hc (k : ℝ) : cosh (k*t) ≤ cosh (k*b) := by
      rw [cosh_le_cosh,abs_mul,abs_mul,abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (Ioo_subset_Icc_self ht)) (abs_nonneg _)
    have hc₁ := (mul_le_mul_of_nonneg_left (hc A) he.le).trans_lt he'
    have hc₂ := (abs_lt.mp (hcosh (A*t))).1
    have hc₃ := mul_lt_mul_of_pos_left hc₂ he
    have hw : P.w t*P.L t = r*K*sinh (K*t) := by
      dsimp [P,near]
      have := cosh_pos (K*t)
      field_simp
    have hw' := (mul_le_mul_of_nonneg_left ((Real.sinh_lt_cosh (K*t)).le.trans (hc K))
      (mul_pos hr hk).le).trans_lt hr'
    rw [(hd t).deriv,hw]
    dsimp [P,near]
    linarith
  refine (hm.monotoneOn hs (right_mem_Icc.mpr (neg_le_self hb.le)) hs.2).trans_lt ?_
  have hpos := mul_pos he (div_pos (sinh_pos_iff.mpr (mul_pos hA hb)) hA)
  dsimp [P,upper,near]
  linear_combination hpos / 2

theorem near_inside (hb : 0 < b) (hk : 0 < K) (hr : 0 < r) (hA : 0 < A)
    (he : 0 < e) (hr' : r*K*cosh (K*b) < 1/8) (he' : e*cosh (A*b) < 1/8)
    (hs : s ∈ J b) :
    let P := near b K r A e
    |P.f s|+2*(P.H s-P.w s) < b := by
  have h₁ := near_upper hb hk hr hA he hr' he' hs
  have h₂ := near_upper hb hk hr hA he hr' he'
    (show -s ∈ J b from ⟨neg_le_neg hs.2,neg_le.mp hs.1⟩)
  simp only [upper,near,mul_neg,cosh_neg,sinh_neg] at *
  rcases le_total 0 (s+e*(-sinh (A*s)/A)) with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  linear_combination h₂

end Axes

end Profile

end RobustWave
