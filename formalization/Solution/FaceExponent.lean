module

public import Solution.ModeControl

/-! Smooth weights for individual faces, with inverse-height powers absorbed into flat functions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Coat

open Real Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {l x y k a b t s J μ M L K : ℝ} {j : ℕ}


def rank (x : ℝ) := 1 + x⁻¹
def value (l x : ℝ) := exp (-l*rank x^2)
def mask (l x : ℝ) := if 0 < x then value l x else 0
def moment (l : ℝ) (j : ℕ) (x : ℝ) := x⁻¹ ^ j * mask l x

theorem rank_gt (hx : 0 < x) : 1 < rank x := lt_add_of_pos_right _ (inv_pos.mpr hx)

theorem mask_pos (hl : 0 < x) : mask l x = value l x := ite_eq_left hl
theorem mask_zero (hl : x ≤ 0) : mask l x = 0 := ite_eq_right hl.not_gt
theorem mask_nonneg (l x : ℝ) : 0 ≤ mask l x := by
  unfold mask value
  split
  · exact (exp_pos _).le
  exact le_rfl

def coeff (j : ℕ) (x : ℝ) := x⁻¹ ^ j * expNegInvGlue x

theorem coeff_reg (j : ℕ) : Sm (coeff j) := by
  simpa only [Polynomial.eval_pow,Polynomial.eval_X] using!
    expNegInvGlue.contDiff_polynomial_eval_inv_mul (n:=⊤) (Polynomial.X ^ j)

theorem coeff_der (j : ℕ) (x : ℝ) :
    HasDerivAt (coeff j) (coeff (j+2) x - j * coeff (j+1) x) x := by
  have hh := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X^j) x
  simp only [Polynomial.derivative_X_pow,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hh
  unfold coeff
  convert hh using 1
  cases j <;> simp only [Nat.cast_zero,zero_mul,Nat.add_sub_cancel] <;> ring

theorem scaled (hl : 0 < l) (j : ℕ) :
    moment l j = fun x ↦ (2*l)⁻¹ ^ j * exp (-l) * coeff j (x/(2*l)) *
      expNegInvGlue (x^2/l) := by
  funext x
  rcases le_or_gt x 0 with hx|hx
  · simp [moment,mask_zero hx,coeff,expNegInvGlue.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hx (by positivity : 0 ≤ 2*l))]
  have ha : 0 < x/(2*l) := by positivity
  have hb : 0 < x^2/l := by positivity
  rw [moment,mask_pos hx,value,coeff,expNegInvGlue,ite_eq_right ha.not_ge,expNegInvGlue,
    ite_eq_right hb.not_ge,show -l*rank x^2 = -l + -(x/(2*l))⁻¹ + -(x^2/l)⁻¹ by
      unfold rank; field_simp; ring,exp_add,exp_add,inv_div,div_eq_mul_inv,mul_pow,inv_pow]
  field_simp
  rw [←mul_pow,one_div,inv_mul_cancel₀ (by positivity),one_pow]

theorem moment_reg (hl : 0 < l) (j : ℕ) : Sm (moment l j) := by
  rw [scaled hl]
  exact (contDiff_const.mul ((coeff_reg j).comp (contDiff_id.div_const _))).mul
    (expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).div_const _))

theorem mask_reg (hl : 0 < l) : Sm (mask l) := by
  rw [show mask l = moment l 0 by ext; simp [moment]]
  exact moment_reg hl 0

end Rays.Coat

end RobustWave
