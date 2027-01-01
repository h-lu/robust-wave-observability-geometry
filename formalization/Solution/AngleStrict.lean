module

public import Solution.AngleTest

/-! Strict signs of the outward wall derivative and all light Hessians at contact. -/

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

theorem abs_mul_bound (hx : |r| ≤ u) (hy : |s| ≤ 1) : -u ≤ r*s ∧ r*s ≤ u :=
  abs_le.mp (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)

theorem Frame.turn_wall (L : Long P b d) (ht : |z.1| ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (he : P.turnTest d s l z = 0) (hw : ‖z.2‖ = 1) :
    fderiv ℝ (P.turnTest d s l) z (0,z.2) < 0 := by
  rw [P.wall_deriv _ _ _ _ hw he]
  have ho := (abs_le.mp (P.offset_small L.small hl ht s)).2
  have hg := test_gap P.apos L.small hl ht
  rw [← equal_gaps] at hg
  unfold μ at hg
  unfold κ at ho
  linarith [slack_pos P.apos d z.1]

theorem Frame.thick_shift (L : Long P b d) (ht : |z.1| ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (s : ℝ) : 0 < thick a d l z - P.offset d s l z.1 := by
  have ho := (abs_le.mp (P.offset_small L.small hl ht s)).2
  have hg := thick_low (z := z) P.apos L.small hl ht
  unfold μ at hg
  unfold κ slack at ho
  linarith [P.apos,mul_le_mul_of_nonneg_left (ht_le ht) P.apos.le]

theorem Frame.turn_light (L : Long P b d) (ht : |z.1| ≤ d) (hl : l ∈ Icc (0:ℝ) 1)
    (hs : s = 1 ∨ s = -1) (he : P.turnTest d s l z = 0) (hx : ‖z.2‖ ≤ 1) :
    Light (P.turnTest d s l) z := by
  intro v hv
  rw [P.light_deriv d s l z hv he]
  have ha := P.apos
  have h₁ := (abs_mul_bound (accel_le ha L.small hl ht)
    ((P.normal_le hs (P.chi d s l z.1) z.2).trans hx)).2
  have h₂ := (abs_mul_bound (le_refl |spin a d l z.1|)
    ((P.normal_le hs (P.chi d s l z.1) v).trans_eq hv)).2
  have h₃ := mul_nonneg (sq_nonneg (spin a d l z.1)) (P.thick_shift (z := z) L ht hl s).le
  have h₄ := (abs_le.mp (P.offsetDD_small L.small hl ht s)).2
  have h₅ := (abs_le.mp (coeffDD_le ha L.small hl μbounds d z.1)).1
  have h₆ := (abs_mul_bound (coeffDD_le ha L.small hl μhalf d z.1)
    (show |‖z.2‖^2| ≤ 1 by rw [abs_of_nonneg (sq_nonneg _)]; exact (sq_le (norm_nonneg _) hx).trans hx)).1
  have h₇ := (abs_mul_bound (coeffD_le ha L.small hl μhalf d z.1)
    (show |⟪z.2,v⟫| ≤ 1 by
      apply (abs_real_inner_le_norm _ _).trans
      simpa [hv] using hx)).1
  have hg := test_gap ha L.small hl ht
  unfold κ at h₁ h₄ h₅ h₆ h₇
  unfold μ at hg
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hg,slack_pos ha d z.1,spin_le ha L.small hl ht]

theorem Frame.exclude_touch (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| < d) (hl : l ∈ Icc (0:ℝ) 1) (hs : s = 1 ∨ s = -1)
    (he : P.turnTest d s l z = 0) (hm : IsLocalMaxOn (P.turnTest d s l) F z) : False :=
  D.no_max hz (abs_lt.mp (by linarith [L.time])) (P.turn_regular d s l z) hm
    (P.turn_wall L ht.le hl he) (P.turn_light L ht.le hl hs he (D.norm_le hz))


end DiskUpper

end RobustWave
