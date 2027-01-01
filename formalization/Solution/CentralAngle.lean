module

public import Solution.HalfDisk
public import Solution.AngleBound

/-! A half-disk centered on the bisector of the two angle bounds. Use the small displacement to estimate the projection directly. -/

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

theorem Frame.center_shift (L : Long P b d) (ht : |t| ≤ 100) : P.shift d t ≤ a^2/10 := by
  have hh : |t| ≤ d := by linarith [L.dlarge]
  have he : 1/2 ≤ a * (d-|t|) := by
    linarith [(div_le_iff₀ P.apos).mp L.large,mul_le_mul_of_nonneg_left ht P.apos.le,L.small]
  have h := ht_time hh
  have h₁ : htWeight d t ≤ 4/κ*a := by
    unfold κ at h ⊢
    linarith [mul_le_mul_of_nonneg_left he (ht_pos d t).le,mul_le_mul_of_nonneg_left h P.apos.le]
  have h₂ := pow_le_pow_left₀ (ht_pos d t).le h₁ 2
  apply (P.shift_le d t).trans
  unfold κ at h₂
  unfold δ
  linarith [sq_nonneg a]

def Frame.bisector : Vec 2 →L[ℝ] ℝ :=
  Real.sin (-(P.h/4096)) • P.Y + Real.cos (-(P.h/4096)) • P.Z

theorem Frame.bisector_le (x : Vec 2) : P.bisector x ≤ ‖x‖ := by
  have h := P.normal_le (Or.inl (rfl : (1:ℝ) = 1)) (-(P.h/4096)) x
  simpa [normal,bisector] using (le_abs_self _).trans h

theorem Frame.bisector_eq (d : ℝ) (z : ℝ × Vec 2) :
    P.R d z * Real.cos |P.angle d z + P.h/4096| =
      P.bisector z.2 + P.shift d z.1 * Real.cos (P.h/4096) := by
  rw [Real.cos_abs,Real.cos_add,mul_sub,← mul_assoc,← mul_assoc,P.cos_angle,P.sin_angle]
  simp [bisector]
  ring

theorem cos_in_arc (ha : 0 < a) (he : |t| ≤ π/2 - a) :
    a/2 ≤ Real.cos |t| := by
  have hh := Real.mul_le_sin (x := π/2-|t|) (by linarith) (by linarith [abs_nonneg t])
  rw [Real.sin_pi_div_two_sub,div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos] at hh
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith [mul_le_mul_of_nonneg_left Real.pi_lt_four.le ha.le]

theorem Frame.center_angle (D : Contact W b F) (L : Long P b d) :
    ∃ z ∈ slab F 100, π/2 - a < |P.angle d z + P.h/4096| := by
  obtain ⟨z,hz,hg⟩ := D.no_half (by linarith [L.time,L.dlarge]) P.bisector P.bisector_le
  refine ⟨z,hz,?_⟩
  by_contra! hn
  have ht : |z.1| ≤ d := by linarith [hz.2,L.dlarge]
  have hr := (P.radius_bounds D L hz.1 ht).1
  have he := mul_le_mul hr (cos_in_arc P.apos hn) (half_pos P.apos).le (P.Rnonneg d z)
  rw [P.bisector_eq] at he
  have hh := mul_le_of_le_one_right (P.shift_pos d z.1).le (Real.cos_le_one (P.h/4096))
  linarith [P.center_shift L hz.2,sq_pos_of_pos P.apos]

theorem Frame.center_sweep (D : Contact W b F) (L : Long P b d) :
    DiskUpper.scale a * (d-100-2/κ) ≤ π/2 - P.h/4096 + 2*a := by
  obtain ⟨z,hz,he⟩ := P.center_angle D L
  have hz' : z ∈ slab F d := ⟨hz.1,by linarith [hz.2,L.dlarge]⟩
  have h₁ := P.angle_bound D L hz' (Or.inl (rfl : (1:ℝ) = 1))
  have h₂ := P.angle_bound D L hz' (Or.inr (rfl : (-1:ℝ) = -1))
  norm_num [saving] at h₁ h₂
  have h₃ := sweep_lower P.apos L.small L.dpos.le z.1
  have h₄ := mul_le_mul_of_nonneg_left hz.2 (scale_pos P.apos L.small).le
  rcases le_total 0 (P.angle d z + P.h/4096) with h|h
  · rw [abs_of_nonneg h] at he
    linarith
  · rw [abs_of_nonpos h] at he
    linarith


end DiskUpper

end RobustWave
