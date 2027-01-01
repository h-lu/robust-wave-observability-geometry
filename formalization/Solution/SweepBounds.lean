module

public import Solution.SweepJets

/-! Bounds needed for the Hessian at first contact. In the acceleration estimate keep the unused part of the angular speed. -/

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

theorem spin_le (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) : |spin a d l t| ≤ pace a d l t := by
  have hp := (pace_bounds ha hu hl ht).1
  rw [spin,abs_mul,abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (slope_le _ _)

theorem accel_le (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) :
    |accel a d l t| ≤ κ * slack a d t + (pace a d l t - |spin a d l t|)/2 := by
  have hp := (pace_bounds ha hu hl ht).1
  have h₁ := slope_le d t
  have h₂ : slope d t ^ 2 ≤ 1 := by nlinarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have h₃ : scale a * l ≤ a :=
    (mul_le_of_le_one_right (scale_pos ha hu).le hl.2).trans (scale_le a)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (ht_pos d t).le
  have h₅ := mul_nonneg (mul_nonneg (scale_pos ha hu).le hl.1) (ht_pos d t).le
  have h₆ := mul_le_of_le_one_right h₅ h₂
  have h₇ : 1 - slope d t ^ 2 ≤ 2*(1-|slope d t|) := by
    nlinarith [sq_nonneg (1-|slope d t|),sq_abs (slope d t)]
  have h₈ := mul_le_mul_of_nonneg_left h₇ hp
  have h₉ := mul_nonneg hp (sub_nonneg.mpr h₂)
  have h₁₀ := spin_le ha hu hl ht
  rw [spin,abs_mul,abs_of_nonneg hp] at h₁₀ ⊢
  unfold accel slack κ
  exact abs_le.mpr (by
    constructor <;> linarith [mul_nonneg h₅ (sq_nonneg (slope d t)),mul_pos ha (ht_pos d t)])

theorem accel_small (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) : |accel a d l t| ≤ a := by
  apply (accel_le ha hu hl ht).trans
  unfold κ slack
  linarith [(pace_bounds ha hu hl ht).2,abs_nonneg (spin a d l t),
    mul_le_mul_of_nonneg_left (ht_le ht) ha.le]

theorem coeff_factor (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) : |(-scale a) * (1-c) * l| ≤ a := by
  have h := scale_pos ha hu
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos h,abs_of_nonneg (sub_nonneg.mpr hc.2),abs_of_nonneg hl.1]
  exact (mul_le_of_le_one_right (mul_nonneg h.le (sub_nonneg.mpr hc.2)) hl.2).trans
    ((mul_le_of_le_one_right h.le (sub_le_self 1 hc.1)).trans (scale_le _))

theorem coeffD_le (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (d t : ℝ) : |coeffD a d l c t| ≤ κ * slack a d t := by
  have h := mul_pos κpos (ht_pos d t)
  rw [coeffD,abs_mul,abs_mul (κ * _),abs_of_pos h]
  exact (mul_le_mul (coeff_factor ha hu hl hc)
    (mul_le_of_le_one_right h.le (slope_le d t)) (by positivity) ha.le).trans_eq
      (by unfold slack; ring)

theorem coeffDD_le (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (d t : ℝ) : |coeffDD a d l c t| ≤ κ^2 * slack a d t := by
  have h := mul_pos (pow_pos κpos 2) (ht_pos d t)
  rw [coeffDD,abs_mul,abs_of_pos h]
  exact (mul_le_mul_of_nonneg_right (coeff_factor ha hu hl hc) h.le).trans_eq
    (by unfold slack; ring)

theorem Frame.shiftD_le (d t : ℝ) : |P.shiftD d t| ≤ P.shift d t := by
  rw [shiftD,abs_mul,abs_of_pos (P.shift_pos _ _)]
  apply mul_le_of_le_one_right (P.shift_pos d t).le
  rw [abs_mul,abs_of_pos (by have := κpos; positivity : 0 < 2*κ)]
  unfold κ
  linarith [slope_le d t]

theorem Frame.shiftDD_le (d t : ℝ) : |P.shiftDD d t| ≤ P.shift d t := by
  rw [shiftDD,abs_mul,abs_of_pos (P.shift_pos _ _)]
  apply mul_le_of_le_one_right (P.shift_pos d t).le
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*κ^2*(slope d t ^ 2+1))]
  unfold κ
  nlinarith [(abs_le.mp (slope_le d t)).1,(abs_le.mp (slope_le d t)).2]


end DiskUpper

end RobustWave
