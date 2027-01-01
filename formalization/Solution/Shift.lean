module

public import Solution.Transverse
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Weights and delays for the moving-origin argument. The displacement uses the square of the time weight, with smaller absolute coefficients. -/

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

def μ : ℝ := 1/1000000
def κ : ℝ := 1/10000000000
def δ : ℝ := 1/1000000000000000000000000
theorem μpos : 0 < μ := by norm_num [μ]
theorem κpos : 0 < κ := by norm_num [κ]
theorem δpos : 0 < δ := by norm_num [δ]

def baseGap := 7 + Real.log (512 * Real.exp 7 / δ^2)
theorem baseGap_ge : 7 ≤ baseGap := by
  apply le_add_of_nonneg_right
  apply Real.log_nonneg
  rw [le_div_iff₀ (pow_pos δpos _),one_mul]
  have he := Real.add_one_le_exp 7
  norm_num [δ]
  linarith

def Frame.delay := baseGap + Real.log (P.h/a)
theorem Frame.delay_ge : 7 ≤ P.delay := by
  exact baseGap_ge.trans (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div P.apos).mpr P.ale)))

def htWeight (d t : ℝ) := weight d κ t
theorem ht_pos (d t : ℝ) : 0 < htWeight d t := weight_pos _ _ _
theorem ht_le (h : |t| ≤ d) : htWeight d t ≤ 1 := weight_le_one h _
theorem ht_le_six (hd : 0 ≤ d) (ht : |t| ≤ d+4) : htWeight d t ≤ 6 := by
  have h := (weight_exp κpos.le hd t).2
  have hl : -κ * (d-|t|) ≤ 1 := by unfold κ; linarith
  exact h.trans (by linarith [Real.exp_le_exp.mpr hl,Real.exp_one_lt_three])

def Frame.shift (d t : ℝ) := δ * (a/P.h) * htWeight d t ^ 2

theorem Frame.shift_pos (d t : ℝ) : 0 < P.shift d t :=
  mul_pos (mul_pos δpos (div_pos P.apos P.hpos)) (pow_pos (ht_pos _ _) _)

theorem Frame.scale : a/P.h ≤ 1 := (div_le_one P.hpos).mpr P.ale
theorem Frame.shift_le (d t : ℝ) : P.shift d t ≤ δ * htWeight d t ^ 2 := by
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_of_le_one_right δpos.le P.scale

theorem Frame.shift_h (d t : ℝ) : P.shift d t * P.h = δ * a * htWeight d t ^ 2 := by
  unfold shift
  have := P.hpos
  field_simp

theorem Frame.shift_small (ht : |t| ≤ d) : P.shift d t ≤ δ * htWeight d t :=
  (P.shift_le d t).trans (mul_le_mul_of_nonneg_left
    (sq_le (ht_pos d t).le (ht_le ht)) δpos.le)

theorem Frame.shift_tiny (hd : 0 ≤ d) (ht : |t| ≤ d+4) : P.shift d t ≤ 1/100 := by
  have h := P.shift_le d t
  have hu : htWeight d t ^ 2 ≤ 36 := by nlinarith [ht_pos d t,ht_le_six hd ht]
  unfold δ at h
  linarith

structure Long (P : Frame W a) (b d : ℝ) : Prop where
  small : a ≤ 1/1000
  large : 1/a ≤ d
  gap : d + P.delay ≤ b

namespace Long
variable {P} (L : Long P b d)
include L
theorem dlarge : 1000 ≤ d :=
  (by have h := P.apos; exact le_trans ((le_div_iff₀ h).mpr (by linarith [L.small])) L.large)
theorem dpos : 0 < d := by linarith [L.dlarge]
theorem time : d+7 ≤ b := by linarith [L.gap,P.delay_ge]
theorem middle (h : |t| ≤ d+4) : |t| ≤ b-2 := by linarith [L.time]
end Long

theorem Frame.decay (L : Long P b d) (ht : |t| ≤ d+4) :
    4 * depthFactor b t ≤ δ * P.shift d t := by
  have hδ := δpos
  have hp := P.hpos
  have ha := P.apos
  have h₀ : 3 - (b-|t|) ≤ -Real.log (512 * Real.exp 7 / δ^2) -
      Real.log (P.h/a) + 2*(-κ * (d-|t|)) := by
    have h := L.gap
    unfold delay baseGap at h
    unfold κ
    linarith
  have he := Real.exp_le_exp.mpr h₀
  rw [Real.exp_sub,Real.exp_add,Real.exp_sub (-Real.log _),Real.exp_neg,Real.exp_log (by positivity),
    Real.exp_log (by positivity),two_mul,Real.exp_add,← sq] at he
  have hl := (weight_exp κpos.le L.dpos.le t).1
  have hm := pow_le_pow_left₀ (by positivity) hl 2
  rw [depthFactor,Real.exp_neg]
  unfold shift htWeight
  calc
    _ ≤ 128 * ((512 * Real.exp 7 / δ^2)⁻¹ / (P.h/a) * Real.exp (-κ * (d-|t|)) ^ 2) :=
      by rw [div_eq_mul_inv] at he; linarith
    _ = (δ^2 * (a/P.h) / Real.exp 7) * (Real.exp (-κ * (d-|t|))/2)^2 := by
      field_simp
      ring
    _ ≤ _ := by
      have hk := (div_le_self (by positivity : 0 ≤ δ^2 * (a/P.h))
        (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 7)))
      apply (mul_le_mul hk hm (by positivity) (by positivity)).trans_eq
      ring

theorem Frame.loss_le (L : Long P b d) (ht : |z.1| ≤ d+4) (hx : ‖z.2‖ ≤ 1) :
    loss 4 b z ≤ δ * P.shift d z.1 * (1-‖z.2‖) :=
  mul_le_mul_of_nonneg_right (P.decay L ht) (sub_nonneg.mpr hx)


end DiskUpper

end RobustWave
