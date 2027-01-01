module

public import Solution.AngleWeights

/-! A closed form for the angular sweep. Its deficit from the limiting constant rate is bounded independently of the window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}
variable {l c : ℝ}

def sweep (a d t : ℝ) := scale a / κ * (htWeight d t - 1 - Real.log (htWeight d t))

def Frame.chi (d s l t : ℝ) := π - P.saving s + a - l * sweep a d t

@[fun_prop] theorem ht_cont (d : ℝ) : Continuous (htWeight d) := by
  unfold htWeight weight
  fun_prop

@[fun_prop] theorem sweep_cont (a d : ℝ) : Continuous (sweep a d) := by
  unfold sweep
  exact continuous_const.mul (((ht_cont d).sub continuous_const).sub
    ((ht_cont d).log fun _ ↦ (ht_pos _ _).ne'))

theorem sweep_zero (a : ℝ) (h : t = -d ∨ t = d) : sweep a d t = 0 := by
  rw [sweep,htWeight,weight_ends _ _ _ h,sub_self,Real.log_one,sub_zero,mul_zero]

theorem sweep_nonneg (ha : 0 < a) (hu : a ≤ 1/1000) (d t : ℝ) : 0 ≤ sweep a d t :=
  mul_nonneg (div_pos (scale_pos ha hu) κpos).le
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (ht_pos _ _)))

theorem ht_log (hd : 0 ≤ d) (t : ℝ) :
    -κ*(d-|t|)-1 ≤ Real.log (htWeight d t) ∧
      Real.log (htWeight d t) ≤ 1 - κ*(d-|t|) := by
  obtain ⟨h₁,h₂⟩ := weight_exp κpos.le hd t
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log (ht_pos d t) h₂
  rw [Real.log_div (by positivity) (by norm_num),Real.log_exp] at h₃
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at h₄
  change _ ≤ Real.log (htWeight d t) at h₃
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem sweep_upper (ha : 0 < a) (hu : a ≤ 1/1000) (ht : |t| ≤ d) :
    sweep a d t ≤ a * ((d-|t|)+1/κ) := by
  have hd := (abs_nonneg _).trans ht
  have he := (ht_log hd t).1
  have hk := κpos
  have hl : htWeight d t - 1 - Real.log (htWeight d t) ≤ κ*(d-|t|)+1 :=
    by linarith [ht_le ht]
  apply (mul_le_mul_of_nonneg_left hl (div_pos (scale_pos ha hu) hk).le).trans
  rw [show scale a / κ * (κ*(d-|t|)+1) = scale a * ((d-|t|)+1/κ) by field_simp]
  exact mul_le_mul_of_nonneg_right (scale_le _) (add_nonneg (sub_nonneg.mpr ht)
    (by positivity))

theorem sweep_lower (ha : 0 < a) (hu : a ≤ 1/1000) (hd : 0 ≤ d) (t : ℝ) :
    scale a * (d-|t|-2/κ) ≤ sweep a d t := by
  have hk := κpos
  have hl : κ*(d-|t|)-2 ≤ htWeight d t - 1 - Real.log (htWeight d t) := by
    linarith [(ht_log hd t).2,ht_pos d t]
  rw [show scale a * (d-|t|-2/κ) = scale a / κ * (κ*(d-|t|)-2) by field_simp]
  exact mul_le_mul_of_nonneg_left hl (div_pos (scale_pos ha hu) hk).le

theorem ht_time (ht : |t| ≤ d) : htWeight d t * (d-|t|) ≤ 2/κ := by
  have hh := sub_nonneg.mpr ht
  apply (mul_le_mul_of_nonneg_right (weight_exp κpos.le ((abs_nonneg _).trans ht) t).2 hh).trans
  rw [neg_mul,Real.exp_neg,le_div_iff₀ κpos]
  have he := Real.add_one_le_exp (κ*(d-|t|))
  have hp := Real.exp_pos (κ*(d-|t|))
  field_simp
  linarith

theorem Frame.chi_sin (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1) (ht : |t| ≤ d) (s : ℝ) :
    htWeight d t * |Real.sin (P.chi d s l t)| ≤ P.h * (5/κ) := by
  have ha := P.apos
  have h₀ := (P.saving_bounds s).1
  have h₁ := (P.saving_bounds s).2
  have h₂ := sweep_nonneg ha hu d t
  have h₃ := mul_le_of_le_one_left h₂ hl.2
  have h₄ := P.hpos
  have he : |Real.sin (P.chi d s l t)| ≤ P.h * (2 + ((d-|t|)+1/κ)) := by
    rw [← Real.sin_pi_sub]
    apply Real.abs_sin_le_abs.trans
    have hh := (sweep_upper ha hu ht).trans (mul_le_mul_of_nonneg_right P.ale
      (add_nonneg (sub_nonneg.mpr ht) (by exact div_nonneg zero_le_one κpos.le)))
    unfold chi
    exact abs_le.mpr (by constructor <;> linarith [mul_nonneg hl.1 h₂,P.ale])
  have hk := κpos
  apply (mul_le_mul_of_nonneg_left he (ht_pos d t).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h₄.le
  have h := ht_time ht
  unfold κ at h ⊢
  linarith [ht_le ht]


end DiskUpper

end RobustWave
