module

public import Solution.Sweep

/-! Exact first and second derivatives of the angle, displacement and radial coefficients on arbitrary straight lines. -/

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

def slope (d t : ℝ) := weightD d κ t / (κ * htWeight d t)
theorem slope_le (d t : ℝ) : |slope d t| ≤ 1 := by
  have hp := mul_pos κpos (ht_pos d t)
  rw [slope,abs_div,abs_of_pos hp,div_le_one hp]
  simpa only [htWeight,abs_of_pos κpos] using (weightD_le d κ t)

theorem ht_along (d : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ htWeight d w.1) z v (κ*htWeight d z.1*slope d z.1*v.1)
      (κ^2*htWeight d z.1*v.1^2) := by
  rw [slope,mul_div_cancel₀ _ (mul_pos κpos (ht_pos d z.1)).ne']
  exact weight_along d κ z v

theorem log_ht_along (d : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ Real.log (htWeight d w.1)) z v (κ*slope d z.1*v.1)
      (κ^2*(1-slope d z.1^2)*v.1^2) := by
  have hp := ht_pos d z.1
  have h := (ht_along d z v).post (φ := Real.log) (Real.contDiffAt_log.mpr hp.ne')
  apply h.eq
  · rw [Real.deriv_log]
    field_simp
  · rw [Real.deriv_log',deriv_inv]
    field_simp
    ring

def spin (a d l t : ℝ) := pace a d l t * slope d t
def accel (a d l t : ℝ) :=
  κ * (pace a d l t * (1-slope d t ^ 2) - scale a * l * htWeight d t * slope d t ^ 2)

theorem Frame.chi_along (d s l : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ P.chi d s l w.1) z v (spin a d l z.1*v.1) (accel a d l z.1*v.1^2) := by
  have h := (((ht_along d z v).sub (Along.const z v 1)).sub
    (log_ht_along d z v)).const_mul (DiskUpper.scale a / κ)
  have he := (Along.const z v (π-P.saving s + a)).sub (h.const_mul l)
  have hk := κpos
  apply he.eq
  · rw [spin,pace_eq]
    field_simp
    ring
  · rw [accel,pace_eq]
    field_simp
    ring

def coeffD (a d l c t : ℝ) :=
  -scale a * (1-c) * l * (κ * htWeight d t * slope d t)
def coeffDD (a d l c t : ℝ) := -scale a * (1-c) * l * (κ^2 * htWeight d t)

theorem coeff_along (a d l c : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ coeff a d l c w.1) z v (coeffD a d l c z.1 * v.1)
      (coeffDD a d l c z.1 * v.1 ^ 2) := by
  have h := ((Along.const z v c).add (((Along.const z v 1).sub
    (ht_along d z v)).const_mul ((1-c)*l))).const_mul (scale a)
  exact h.eq (by unfold coeffD; ring) (by unfold coeffDD; ring)

def Frame.shiftD (d t : ℝ) := P.shift d t * (2*κ*slope d t)
def Frame.shiftDD (d t : ℝ) := P.shift d t * (2*κ^2*(slope d t ^ 2+1))

theorem Frame.shift_along (d : ℝ) (z v : ℝ × Vec 2) :
    Along (fun w ↦ P.shift d w.1) z v (P.shiftD d z.1*v.1) (P.shiftDD d z.1*v.1^2) := by
  have h := (ht_along d z v).sq.const_mul (δ * (a/P.h))
  exact h.eq (by unfold shiftD shift; ring) (by unfold shiftDD shift; ring)


end DiskUpper

end RobustWave
