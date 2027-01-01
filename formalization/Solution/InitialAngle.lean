module

public import Solution.Polar

/-! The angle comparison at the start of deformation and on both time faces, including the lower left part of the rim. -/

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

def Frame.saving (s : ℝ) : ℝ := if s = 1 then P.h/2048 else 0
theorem Frame.saving_bounds (s : ℝ) : 0 ≤ P.saving s ∧ P.saving s ≤ P.h/2048 := by
  unfold saving
  split <;> constructor <;> linarith [P.hpos]

theorem arcsin_twice (h : r ∈ Icc (0:ℝ) 1) : Real.arcsin r ≤ 2*r := by
  have he := Real.mul_le_sin (Real.arcsin_nonneg.mpr h.1) (Real.arcsin_le_pi_div_two r)
  rw [Real.sin_arcsin (by linarith [h.1]) h.2,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at he
  linarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le h.1]

theorem Frame.downward_gap (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) (hs : s = 1 ∨ s = -1) (hg : π/2 ≤ s * P.angle d z) :
    (P.saving s - a)*P.R d z + 4*μ*a < s * P.Y z.2 := by
  have hu := P.angle_le hs d z
  have hr := P.Rnonneg d z
  have hb : P.Z z.2 ≤ -P.shift d z.1 := by
    have he := Real.cos_nonpos_of_pi_div_two_le_of_le hg (by linarith [Real.pi_pos])
    linarith [mul_nonpos_of_nonneg_of_nonpos hr he,P.signed_cos hs d z]
  have hy : 0 ≤ s * P.Y z.2 := by
    rw [← P.signed_sin hs d z]
    exact mul_nonneg hr (Real.sin_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hu⟩)
  have hy' := P.off_cut D L hz (by linarith) hb
  have ha := P.apos
  have har := mul_nonneg ha.le hr
  unfold saving μ
  rcases hs with rfl|rfl
  · simp only [one_mul,ite_true] at hy ⊢
    have hh := P.right_clear D L hz ht hb (hy.lt_of_ne (Ne.symm hy'))
    linarith [mul_nonneg P.hpos.le hr]
  · simp only [neg_one_mul,neg_eq_self,one_ne_zero,ite_false] at hy ⊢
    rcases le_total (-1/2) (P.Z z.2) with he|he
    · have hl := (P.below D L hz (by linarith) hb).1
      rw [abs_of_nonpos (by linarith : P.Y z.2 ≤ 0)] at hl
      linarith [mul_le_mul_of_nonneg_left he ha.le]
    · have hl : 1/3 ≤ P.R d z := by
        have hm := (abs_le.mp (P.Zle z.2)).1
        linarith [P.Rge d z,P.shift_tiny L.dpos.le (show |z.1| ≤ d+4 by linarith)]
      linarith [mul_le_mul_of_nonneg_left hl ha.le]

theorem Frame.initial_angle (D : Contact W b F) (L : Long P b d) (hz : z ∈ F)
    (ht : |z.1| ≤ d) (hs : s = 1 ∨ s = -1) (hp : 0 ≤ r) (hu : r ≤ 2*μ*a) :
    s * P.angle d z + Real.arcsin (r/P.R d z) < π - P.saving s + a := by
  have ha := P.apos
  have hr := (P.radius_bounds D L hz ht).1
  have hR : 0 < P.R d z := by linarith
  have har := arcsin_twice (r := r/P.R d z)
    ⟨div_nonneg hp hR.le,(div_le_one hR).mpr (by unfold μ at hu; linarith)⟩
  have har' := mul_le_mul_of_nonneg_right har hR.le
  rw [mul_assoc,div_mul_cancel₀ _ hR.ne'] at har'
  rcases le_total (s * P.angle d z) (π/2) with he|he
  · have hsmall : Real.arcsin (r/P.R d z) ≤ 1/4 := by
      apply le_of_mul_le_mul_right _ hR
      unfold μ at hu
      linarith
    linarith [Real.pi_gt_three,(P.saving_bounds s).2,P.hle]
  · have h := Real.sin_le (sub_nonneg.mpr (P.angle_le hs d z))
    rw [Real.sin_pi_sub] at h
    apply lt_of_mul_lt_mul_left _ hR.le
    linarith [mul_le_mul_of_nonneg_left h hR.le,P.signed_sin hs d z,
      P.downward_gap D L hz ht hs he]


end DiskUpper

end RobustWave
