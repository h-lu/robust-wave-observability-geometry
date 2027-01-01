module

public import Solution.DiskComparison
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Bearings along chords in a real-linear image of the disk. Real.Angle handles the lift modulo 2π. -/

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
open Real (Angle)
variable {u p y : Vec 2} {B : Vec 2 ≃L[ℝ] ℂ} {r s : ℝ} {c m n : ℂ}

def turn (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
theorem turn_ne (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _
@[simp] theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem arg_turn (t : ℝ) : ((turn t).arg : Angle) = t := by
  rw [turn,Complex.arg_exp_mul_I,Angle.coe_toIocMod]

theorem coe_injective_near (h : (r:Angle) = s) (hd : |r-s| < 2*π) : r = s := by
  obtain ⟨k,hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  rcases lt_trichotomy k 0 with hn|hn|hn
  · have he : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · rw [hn,Int.cast_zero,mul_zero] at hk
    exact sub_eq_zero.mp hk
  · have he : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [Real.pi_pos]

theorem ne_of_pos_re (h : 0 < m.re) : m ≠ 0 := fun e ↦ by simp [e] at h
theorem small_of_pos_re (h : 0 < m.re) : |m.arg| < π/2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)

theorem coe_diff (hm : 0 < (c*m).re) (hn : 0 < (c*n).re) :
    (((c*m).arg - (c*n).arg : ℝ) : Angle) = (m.arg:Angle) - n.arg := by
  obtain ⟨hc,hm'⟩ := mul_ne_zero_iff.mp (ne_of_pos_re hm)
  have hn' := (mul_ne_zero_iff.mp (ne_of_pos_re hn)).2
  rw [Angle.coe_sub,Complex.arg_mul_coe_angle hc hm',Complex.arg_mul_coe_angle hc hn',
    add_sub_add_left_eq_sub]

theorem common_halfplane (hm : 0 < (c*m).re) (hn : 0 < (c*n).re)
    (h : (r:Angle) = (m.arg:Angle) - n.arg) (hr : |r| ≤ π) :
    r = (c*m).arg - (c*n).arg := by
  apply coe_injective_near (h.trans (coe_diff hm hn).symm)
  have h₁ := abs_lt.mp (small_of_pos_re hm)
  have h₂ := abs_lt.mp (small_of_pos_re hn)
  have h₃ := abs_le.mp hr
  exact abs_lt.mpr (by constructor <;> linarith)

theorem ratio_slit (B : Vec 2 ≃L[ℝ] ℂ) (h : x ∉ segment ℝ u v) :
    B (v-x) / B (u-x) ∈ Complex.slitPlane := by
  have hu : B (u-x) ≠ 0 := by
    rw [map_ne_zero_iff _ B.injective,sub_ne_zero]
    exact fun e ↦ h (e ▸ left_mem_segment ℝ u v)
  rw [Complex.mem_slitPlane_iff]
  by_contra! bad
  let r := (B (v-x) / B (u-x)).re
  have h0 : r ≤ 0 := bad.1
  have eq : ((r:ℂ) * B (u-x)) = B (v-x) := by
    apply (eq_div_iff hu).mp
    exact Complex.ext rfl bad.2.symm
  have e : r • (u-x) = v-x := B.injective (by rw [map_smul,Complex.real_smul,eq])
  have h1 : 0 < 1-r := by linarith
  apply h
  refine ⟨-r/(1-r),1/(1-r),div_nonneg (neg_nonneg.mpr h0) h1.le,by positivity,
    by field_simp; ring,?_⟩
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,one_smul,← smul_add]
  apply (inv_smul_eq_iff₀ h1.ne').mpr
  rw [smul_sub] at e
  rw [neg_smul,sub_smul,one_smul]
  exact sub_eq_zero.mp (by linear_combination (norm := module) -e)


end DiskUpper

end RobustWave
