module

public import Solution.CoreMass

/-! Phase comparison with the positive integral and control of the first radial derivative. Both errors are measured relative to the same nonzero scalar. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
namespace Kernel
open Real
variable {d k j : ℕ} {y z : ℂ} {s t r a b N : ℝ} {p x : Vec d}
variable {T : ℝ} {w u : ℝ × Vec d}

open Aperture
local notation "Sm" => ContDiff ℝ ∞

def carrier (y z : ℂ) := Complex.exp (y-z)
def leading (d : ℕ) (y z : ℂ) := carrier y z * mass d 0 z.re

theorem leading_norm (d : ℕ) (y z : ℂ) :
    ‖leading d y z‖ = ‖carrier y z‖ * mass d 0 z.re := by
  rw [leading,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg ..)]

theorem part_norm (d k : ℕ) (y z : ℂ) (hs : 0 ≤ s) :
    ‖part d k y z s‖ = ‖carrier y z‖ * density d k z.re s := by
  have hh : 0 ≤ amp d k s :=
    mul_nonneg (pow_nonneg (sinh_nonneg_iff.mpr hs) _) (pow_nonneg (cosh_pos _).le _)
  rw [part,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh,Complex.norm_exp,carrier,
    Complex.norm_exp,density,mul_left_comm,← exp_add]
  simp [Complex.mul_re]

theorem upper (d k : ℕ) (y z : ℂ) :
    ‖radial d k y z‖ ≤ ‖carrier y z‖ * mass d k z.re := by
  unfold mass
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((density_int d k z.re).const_mul _) <|
    (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ (part_norm d k y z hs.1).le

theorem upper_basic (d k : ℕ) (y : ℂ) (hz : 0 ≤ z.re) :
    ‖radial d k y z‖ ≤ ‖carrier y z‖ * (cosh 1 ^ k * sinh 1 ^ (d-1)) :=
  (upper d k y z).trans (mul_le_mul_of_nonneg_left ((compare d k z.re).trans
    (mul_le_mul_of_nonneg_left (mass_bound d hz) (pow_nonneg (cosh_pos _).le _))) (norm_nonneg _))

theorem phase_factor (d : ℕ) (y z : ℂ) (s : ℝ) :
    part d 0 y z s = carrier y z * density d 0 z.re s *
      Complex.exp (Complex.I * ((z.im * (1-cosh s) : ℝ) : ℂ)) := by
  have he : y - z*(cosh s : ℂ) = (y-z) + ((z.re-z.re*cosh s : ℝ) : ℂ) +
      Complex.I * ((z.im * (1-cosh s) : ℝ) : ℂ) := by
    rw [show y-z = y-(z.re + z.im*Complex.I) by rw [Complex.re_add_im]]
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  rw [part, he,Complex.exp_add, Complex.exp_add,carrier,density,
    Complex.ofReal_mul (amp d 0 s),Complex.ofReal_exp]
  ring

theorem moment_diff (d : ℕ) (a s : ℝ) :
    density d 2 a s - density d 0 a s = density d 0 a s * (cosh s ^ 2-1) := by
  simp only [density,amp,pow_zero]; ring

theorem phase_loss (d : ℕ) (y z : ℂ) (hs : 0 ≤ s) :
    ‖part d 0 y z s - carrier y z * density d 0 z.re s‖ ≤
      ‖carrier y z‖ * |z.im| * (density d 2 z.re s - density d 0 z.re s) := by
  rw [phase_factor,← mul_sub_one,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (density_pos d 0 z.re hs),moment_diff]
  have hc := one_le_cosh s
  apply (mul_le_mul_of_nonneg_left (norm_exp_I_mul_ofReal_sub_one_le)
    (mul_nonneg (norm_nonneg _) (density_pos d 0 z.re hs))).trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (sub_nonpos.mpr hc)]
  have he := mul_le_mul_of_nonneg_left (show -(1-cosh s) ≤ cosh s^2-1 by nlinarith)
    (mul_nonneg (mul_nonneg (norm_nonneg (carrier y z)) (abs_nonneg z.im))
      (density_pos d 0 z.re hs))
  linarith

theorem first_loss (d : ℕ) (y z : ℂ) (hs : 0 ≤ s) :
    ‖part d 1 y z s - part d 0 y z s‖ ≤
      ‖carrier y z‖ * (density d 2 z.re s - density d 0 z.re s) := by
  have he : part d 1 y z s - part d 0 y z s =
      part d 0 y z s * ((cosh s - 1:ℝ):ℂ) := by
    simp only [part,amp,pow_zero,pow_one,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he,norm_mul,part_norm d 0 y z hs,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (one_le_cosh s)),moment_diff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith [one_le_cosh s])
    (density_pos d 0 z.re hs)) (norm_nonneg _)

theorem phase_compare (d : ℕ) (y z : ℂ) :
    ‖radial d 0 y z - leading d y z‖ ≤
      ‖carrier y z‖ * |z.im| * (mass d 2 z.re - mass d 0 z.re) := by
  unfold leading mass radial
  erw [← integral_complex_ofReal,← integral_const_mul,
    ← integral_sub (int d 0 y z) (((density_int d 0 z.re).ofReal).const_mul _),
    ← integral_sub (density_int ..) (density_int ..),← integral_const_mul]
  exact norm_integral_le_of_norm_le (((density_int d 2 z.re).fun_sub
    (density_int d 0 z.re)).const_mul _) <|
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ phase_loss d y z hs.1

theorem first_compare (d : ℕ) (y z : ℂ) :
    ‖radial d 1 y z - radial d 0 y z‖ ≤
      ‖carrier y z‖ * (mass d 2 z.re - mass d 0 z.re) := by
  unfold mass radial
  rw [← integral_sub (int ..) (int ..),← integral_sub (density_int ..) (density_int ..),
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le (((density_int d 2 z.re).fun_sub
    (density_int d 0 z.re)).const_mul _) <|
    (ae_restrict_mem measurableSet_Icc).mono fun _ hs ↦ first_loss d y z hs.1

end Kernel
end StarFront

end RobustWave
