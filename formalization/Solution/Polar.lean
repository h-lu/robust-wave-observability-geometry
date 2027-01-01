module

public import Solution.Bottom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Continuous principal polar angle on the time slab. The branch cut goes through the chosen observed point. -/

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

def Frame.polar (d : ℝ) (z : ℝ × Vec 2) :=
  ((P.Z z.2 + P.shift d z.1 : ℝ) : ℂ) + (P.Y z.2 : ℂ) * Complex.I

def Frame.angle (d : ℝ) (z : ℝ × Vec 2) := (P.polar d z).arg

@[simp] theorem Frame.re_polar (d : ℝ) (z : ℝ × Vec 2) :
    (P.polar d z).re = P.Z z.2 + P.shift d z.1 := by simp [polar]
@[simp] theorem Frame.im_polar (d : ℝ) (z : ℝ × Vec 2) :
    (P.polar d z).im = P.Y z.2 := by simp [polar]
theorem Frame.norm_polar (d : ℝ) (z : ℝ × Vec 2) : ‖P.polar d z‖ = P.R d z := by
  have he : ‖P.polar d z‖ ^ 2 = P.R d z ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,P.re_polar,P.im_polar,P.Rsq]
    ring
  nlinarith [P.Rnonneg d z,norm_nonneg (P.polar d z)]

theorem Frame.sin_angle (d : ℝ) (z : ℝ × Vec 2) : P.R d z * Real.sin (P.angle d z) = P.Y z.2 := by
  rw [angle,← P.norm_polar,Complex.norm_mul_sin_arg,P.im_polar]

theorem Frame.cos_angle (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z * Real.cos (P.angle d z) = P.Z z.2 + P.shift d z.1 := by
  rw [angle,← P.norm_polar,Complex.norm_mul_cos_arg,P.re_polar]

theorem Frame.signed_sin (hs : s = 1 ∨ s = -1) (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z * Real.sin (s * P.angle d z) = s * P.Y z.2 := by
  rcases hs with rfl|rfl <;> simp [P.sin_angle]
theorem Frame.signed_cos (hs : s = 1 ∨ s = -1) (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z * Real.cos (s * P.angle d z) = P.Z z.2 + P.shift d z.1 := by
  rcases hs with rfl|rfl <;> simp [P.cos_angle]

theorem Frame.angle_le (hs : s = 1 ∨ s = -1) (d : ℝ) (z : ℝ × Vec 2) :
    s * P.angle d z ≤ π := by
  have h := abs_le.mp (Complex.abs_arg_le_pi (P.polar d z))
  unfold angle
  rcases hs with rfl|rfl <;> linarith

@[fun_prop] theorem Frame.continuous_shift (d : ℝ) : Continuous (P.shift d) := by
  unfold shift htWeight weight
  fun_prop
@[fun_prop] theorem Frame.continuous_R (d : ℝ) : Continuous (P.R d) := by
  unfold R
  fun_prop
@[fun_prop] theorem Frame.continuous_polar (d : ℝ) : Continuous (P.polar d) := by
  unfold polar
  fun_prop

theorem Frame.angle_cont (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) : ContinuousAt (P.angle d) z := by
  have h : P.polar d z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff,P.re_polar,P.im_polar]
    exact or_iff_not_imp_left.mpr fun he ↦ P.off_cut D L hz (by linarith) (by linarith)
  exact (Complex.continuousAt_arg h).comp (P.continuous_polar d).continuousAt

theorem Frame.radius_bounds (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) : 9*a/10 ≤ P.R d z ∧ P.R d z ≤ 2 := by
  constructor
  · linarith [P.radial_clear D L hz ht,mul_le_mul_of_nonneg_left (ht_le ht) P.apos.le]
  · linarith [P.Rle d z,P.shift_tiny L.dpos.le (show |z.1| ≤ d+4 by linarith),D.norm_le hz]

theorem Frame.right_clear (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) (hb : P.Z z.2 ≤ -P.shift d z.1) (hy : 0 < P.Y z.2) :
    (a+P.h * P.R d z)/1024 ≤ P.Y z.2 := by
  rcases le_total (P.Z z.2) (-1/2) with h|h
  · linarith [P.lower_bound D L hz ht h hy,P.ale,P.hpos,
      mul_le_mul_of_nonneg_left (P.radius_bounds D L hz ht).2 P.hpos.le]
  · obtain ⟨h₁,h₂⟩ := P.below D L hz (by linarith) hb
    rw [abs_of_pos hy] at h₁
    have hr : P.R d z ≤ P.Y z.2 - P.Z z.2 := by
      have h₀ := P.Rsq d z
      have h₃ := P.shift_pos d z.1
      nlinarith [P.Rnonneg d z,mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith : P.Z z.2 ≤ 0)]
    linarith [mul_le_mul_of_nonneg_left hr P.hpos.le,
      mul_le_mul_of_nonneg_right P.hle hy.le,h₂ h hy,mul_le_mul_of_nonneg_left h P.apos.le]


end DiskUpper

end RobustWave
