module

public import Solution.InitialAngle

/-! An interpolating family of quadratic tests with equal consecutive gaps. Both ends of the homotopy use the same time weight. -/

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

def scale (a : ℝ) := a * (1-8*a)
def coeff (a d l c t : ℝ) := scale a * (c + (1-c) * l * (1-htWeight d t))
def pace (a d l t : ℝ) := coeff a d l 0 t
def A (a d l t : ℝ) := coeff a d l μ t
def q (a d l t : ℝ) := coeff a d l (μ/2) t
def thick (a d l : ℝ) (z : ℝ × Vec 2) := A a d l z.1 + q a d l z.1 * ‖z.2‖^2
def slack (a d t : ℝ) := a * htWeight d t

theorem slack_pos (ha : 0 < a) (d t : ℝ) : 0 < slack a d t := mul_pos ha (ht_pos _ _)

theorem scale_le (a : ℝ) : scale a ≤ a := by unfold scale; nlinarith [sq_nonneg a]
theorem scale_low (ha : 0 < a) (hu : a ≤ 1/1000) : a/2 ≤ scale a := by
  unfold scale
  nlinarith

theorem scale_pos (ha : 0 < a) (hu : a ≤ 1/1000) : 0 < scale a :=
  (half_pos ha).trans_le (scale_low ha hu)

theorem μbounds : μ ∈ Icc (0:ℝ) 1 := by norm_num [μ]
theorem μhalf : μ/2 ∈ Icc (0:ℝ) 1 := by norm_num [μ]

theorem pace_eq (a d l t : ℝ) : pace a d l t = scale a * l * (1-htWeight d t) := by
  simp [pace,coeff,mul_assoc]

theorem coeff_bounds (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (ht : |t| ≤ d) :
    scale a * c ≤ coeff a d l c t ∧ coeff a d l c t ≤ scale a := by
  have h := ht_le ht
  have hs := scale_pos ha hu
  have h₁ := mul_nonneg (sub_nonneg.mpr hc.2) hl.1
  unfold coeff
  constructor
  · exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg h₁ (sub_nonneg.mpr h))) hs.le
  · apply mul_le_of_le_one_right hs.le
    linarith [mul_le_of_le_one_right h₁ (sub_le_self 1 (ht_pos d t).le),
      mul_le_of_le_one_right (sub_nonneg.mpr hc.2) hl.2]

theorem pace_bounds (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1) (ht : |t| ≤ d) :
    0 ≤ pace a d l t ∧ pace a d l t ≤ a := by
  obtain ⟨hx,hy⟩ := coeff_bounds ha hu hl (left_mem_Icc.mpr zero_le_one) ht
  exact ⟨by rw [mul_zero] at hx; exact hx,hy.trans (scale_le a)⟩

theorem equal_gaps (a d l t : ℝ) : A a d l t - q a d l t = q a d l t - pace a d l t := by
  unfold A q pace coeff
  ring

theorem test_gap (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1) (ht : |t| ≤ d) :
    μ/4 * slack a d t ≤ q a d l t - pace a d l t := by
  have hh := sub_nonneg.mpr (ht_le ht)
  have he : htWeight d t ≤ 1 - l*(1-htWeight d t) := by
    linarith [mul_le_of_le_one_left hh hl.2]
  have hm := mul_le_mul (scale_low ha hu) he (ht_pos d t).le (scale_pos ha hu).le
  unfold q pace coeff slack
  linarith [mul_le_mul_of_nonneg_left hm μpos.le]

theorem A_upper (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1) (ht : |t| ≤ d) :
    A a d l t ≤ scale a - slack a d t / 4 := by
  have hh := sub_nonneg.mpr (ht_le ht)
  have he : htWeight d t ≤ 1 - l*(1-htWeight d t) := by
    linarith [mul_le_of_le_one_left hh hl.2]
  have hm := mul_le_mul (scale_low ha hu) he (ht_pos d t).le (scale_pos ha hu).le
  unfold A coeff slack μ
  linarith [mul_pos ha (ht_pos d t)]

theorem thick_low (ha : 0 < a) (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |z.1| ≤ d) : μ/2 * a ≤ thick a d l z := by
  have hs := scale_pos ha hu
  have h₁ := (coeff_bounds ha hu hl μbounds ht).1
  have h₂ := (mul_pos hs (half_pos μpos)).le.trans (coeff_bounds ha hu hl μhalf ht).1
  unfold thick A q
  linarith [mul_nonneg h₂ (sq_nonneg ‖z.2‖),mul_le_mul_of_nonneg_right (scale_low ha hu) μpos.le]

theorem Frame.thick_lt (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) (hl : l ∈ Icc (0:ℝ) 1) : thick a d l z < P.R d z := by
  have ha := P.apos
  have hn := D.norm_le hz
  have hq : q a d l z.1 ≤ a := (coeff_bounds ha L.small hl μhalf ht).2.trans (scale_le a)
  have hsq := (sq_le (norm_nonneg _) hn).trans (P.Rge d z)
  have hh := mul_le_mul hq hsq (sq_nonneg _) ha.le
  have hd := mul_le_mul_of_nonneg_left (P.shift_small ht) ha.le
  have hr := mul_le_mul_of_nonneg_left (P.radial_clear D L hz ht)
    (by linarith [L.small] : 0 ≤ 1-a)
  have hA := A_upper ha L.small hl ht
  unfold DiskUpper.scale slack at hA
  unfold δ at hd
  unfold thick
  linarith [mul_pos ha (ht_pos d z.1),sq_pos_of_pos ha,
    mul_pos (sq_pos_of_pos ha) (ht_pos d z.1)]

theorem thick_start (ha : 0 < a) (hu : a ≤ 1/1000) (hn : ‖z.2‖ ≤ 1)
    (h : l = 0 ∨ z.1 = -d ∨ z.1 = d) : thick a d l z ≤ 2*μ*a := by
  have he : l * (1-htWeight d z.1) = 0 := by
    rcases h with rfl|he
    · rw [zero_mul]
    · rw [htWeight,weight_ends _ _ _ he,sub_self,mul_zero]
  have hc (c : ℝ) : coeff a d l c z.1 = scale a * c := by
    rw [coeff,mul_assoc (1-c),he,mul_zero,add_zero]
  unfold thick A q
  rw [hc,hc]
  have hp := mul_pos (scale_pos ha hu) μpos
  linarith [mul_le_mul_of_nonneg_left ((sq_le (norm_nonneg _) hn).trans hn) hp.le,
    mul_le_mul_of_nonneg_right (scale_le a) μpos.le]


end DiskUpper

end RobustWave
