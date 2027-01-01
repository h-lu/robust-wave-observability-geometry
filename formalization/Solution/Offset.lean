module

public import Solution.SweepBounds

/-! The projection of the shifted center onto the rotating normal and its second derivative. -/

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

def Frame.offset (d s l t : ℝ) := P.shift d t * Real.sin (P.chi d s l t)
def Frame.offsetD (d s l t : ℝ) :=
  P.shiftD d t * Real.sin (P.chi d s l t) +
    P.shift d t * (Real.cos (P.chi d s l t) * spin a d l t)
def Frame.offsetDD (d s l t : ℝ) :=
  P.shiftDD d t * Real.sin (P.chi d s l t) +
    2 * P.shiftD d t * (Real.cos (P.chi d s l t) * spin a d l t) +
    P.shift d t * (-Real.sin (P.chi d s l t) * spin a d l t ^ 2 +
      Real.cos (P.chi d s l t) * accel a d l t)

theorem Frame.offset_along (d s l : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ P.offset d s l w.1) z v
      (P.offsetD d s l z.1*v.1) (P.offsetDD d s l z.1*v.1^2) := by
  have h := (P.shift_along d z v).mul (P.chi_along d s l z v).sin
  exact h.eq (by unfold offsetD; ring) (by unfold offsetDD; ring)

theorem Frame.offset_aux (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) (s : ℝ) :
    P.shift d t * |Real.sin (P.chi d s l t)| ≤ δ * (5/κ) * slack a d t := by
  have h := mul_le_mul_of_nonneg_left (P.chi_sin hu hl ht s)
    (mul_pos (mul_pos δpos (div_pos P.apos P.hpos)) (ht_pos d t)).le
  unfold shift slack
  have hp := P.hpos
  convert! h using 1
  · ring
  · field_simp

theorem Frame.offset_small (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) (s : ℝ) : |P.offset d s l t| ≤ κ * slack a d t := by
  rw [offset,abs_mul,abs_of_pos (P.shift_pos _ _)]
  apply (P.offset_aux hu hl ht s).trans
  exact mul_le_mul_of_nonneg_right (by norm_num [δ,κ]) (slack_pos P.apos d t).le

theorem offsetDD_bound {D U V f g y : ℝ} (ha : 0 < a) (hu : a ≤ 1/1000)
    (hd : 0 ≤ D) (h₁ : |U| ≤ D) (h₂ : |V| ≤ D) (hf : |f| ≤ a) (hg : |g| ≤ a) :
    |V * Real.sin y + 2*U*(Real.cos y * f) + D*(-Real.sin y * f^2 + Real.cos y * g)| ≤
    D * |Real.sin y| + 4*D*a := by
  have hc := Real.abs_cos_le_one y
  have hs := Real.abs_sin_le_one y
  have h₃ : |Real.cos y * f| ≤ a := by
    rw [abs_mul]
    simpa using mul_le_mul hc hf (abs_nonneg _) zero_le_one
  have h₄ : |Real.cos y * g| ≤ a := by
    rw [abs_mul]
    simpa using mul_le_mul hc hg (abs_nonneg _) zero_le_one
  have h₅ : |-Real.sin y * f^2| ≤ a := by
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg f)]
    apply (mul_le_of_le_one_left (sq_nonneg _) hs).trans
    nlinarith [(abs_le.mp hf).1,(abs_le.mp hf).2]
  have h₆ := (abs_add_le (-Real.sin y * f^2) (Real.cos y * g)).trans (add_le_add h₅ h₄)
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul V,abs_mul (2*U),abs_mul 2,abs_mul D,abs_of_nonneg hd,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg (Real.sin y)),
    mul_le_mul h₁ h₃ (abs_nonneg _) hd,mul_le_mul_of_nonneg_left h₆ hd]

theorem Frame.offsetDD_small (hu : a ≤ 1/1000) (hl : l ∈ Icc (0:ℝ) 1)
    (ht : |t| ≤ d) (s : ℝ) : |P.offsetDD d s l t| ≤ κ * slack a d t := by
  have h := (spin_le P.apos hu hl ht).trans (pace_bounds P.apos hu hl ht).2
  apply (offsetDD_bound (y := P.chi d s l t) P.apos hu (P.shift_pos d t).le (P.shiftD_le d t)
    (P.shiftDD_le d t) h (accel_small P.apos hu hl ht)).trans
  have h₁ := P.offset_aux hu hl ht s
  have h₂ : P.shift d t * a ≤ δ * slack a d t := by
    unfold slack
    linarith [mul_le_mul_of_nonneg_right (P.shift_small ht) P.apos.le]
  unfold δ κ at h₁
  unfold δ at h₂
  unfold κ
  linarith [slack_pos P.apos d t]


end DiskUpper

end RobustWave
