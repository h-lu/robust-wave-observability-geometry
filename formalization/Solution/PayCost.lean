module

public import Solution.CostAbsorption

/-! Absorb the exponentially small remainder at the scale 1 + M^(2/3) and retain a common coefficient for every component count. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz
open Real
variable {V K C D t M I R Q : ℝ}

theorem scale_cube (hM : 0 ≤ M) (ht : M^(2/3:ℝ) ≤ t) : M^2 ≤ t^3 := by
  have he : (M^(2/3:ℝ))^3 = M^2 := by
    rw [← Real.rpow_mul_natCast hM]
    norm_num
  exact he.symm.le.trans (pow_le_pow_left₀ (by positivity) ht 3)

theorem exp_remainder
    (ht : 2*V*C ^ 2 + 2*(C*M^(2/3:ℝ)) ≤ t) :
    exp (-t)*(V*(upperCost C M)^2) ≤ 1/2 := by
  have he := (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
    (Real.add_one_le_exp (2*V*C ^ 2))
  rw [Real.exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have hh := mul_le_mul_of_nonneg_right he (exp_pos (2*(C*M^(2/3:ℝ)))).le
  rw [← Real.exp_add] at hh
  have hi := hh.trans (Real.exp_le_exp.mpr ht)
  rw [two_mul (C*_ ),Real.exp_add] at hi
  unfold upperCost
  linarith only [hi]

theorem pay (hV : 0 ≤ V) (hC : 0 < C) (hK : 0 ≤ K)
    (_hI : 0 ≤ I) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (ht : 2*V*C ^ 2 + 2*(C*M^(2/3:ℝ)) ≤ t)
    (h : I^2 ≤ exp (K*t)*Q^2 + exp (-t)*R)
    (hr : R ≤ V*(upperCost C M*I)^2) :
    upperCost C M * I ≤ upperCost C M * (2*exp (K*t))*Q := by
  have hu := mul_le_mul_of_nonneg_left hr (exp_pos (-t)).le
  have hv := mul_le_mul_of_nonneg_right (exp_remainder ht) (sq_nonneg I)
  have hi : I^2 ≤ 2*exp (K*t)*Q^2 := by linarith only [h,hu,hv]
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have he := one_le_exp (x := K*t) (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (upperCost_pos hC _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hi.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [he,sq_nonneg (exp (K*t)-1)]) (sq_nonneg _))

theorem pay_cost (hV : 0 ≤ V) (hC : 0 < C) (hK : 0 ≤ K) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ M : ℝ, 0 ≤ M → ∃ t : ℝ, 1 ≤ t ∧ M^2 ≤ t^3 ∧
      ∀ I R Q : ℝ, 0 ≤ I → 0 ≤ Q →
        I^2 ≤ exp (K*t)*Q^2 + exp (-t)*R → R ≤ V*(upperCost C M*I)^2 →
        upperCost C M*I ≤ upperCost C' M*Q := by
  let D := 1 + 2*V*C ^ 2 + 2*C
  let C' := 2*C*exp (K*D) + (C+K*D)
  have hD : 0 < D := by unfold D; positivity
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨C',hC',fun M hM ↦ ?_⟩
  let a := M^(2/3:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  let t := D + D*a
  have hd : 1 ≤ D := by unfold D; linarith only [hC,mul_nonneg hV (sq_nonneg C)]
  have ht : 1 ≤ t := hd.trans (le_add_of_nonneg_right (by positivity))
  have ht' : a ≤ t := (le_mul_of_one_le_left ha hd).trans (le_add_of_nonneg_left hD.le)
  have ht'' : 2*V*C ^ 2 + 2*(C*a) ≤ t := by
    unfold t D
    linarith only [hC,ha,mul_nonneg (mul_nonneg hV (sq_nonneg C)) ha]
  refine ⟨t,ht,scale_cube hM ht',fun I R Q hI hQ h hr ↦
    (pay hV hC hK hI hQ hM ht'' h hr).trans (mul_le_mul_of_nonneg_right ?_ hQ)⟩
  calc
    upperCost C M * (2*exp (K*t)) = 2*C*exp (K*D)*exp ((C+K*D)*a) := by
      unfold upperCost t a
      rw [mul_add K,exp_add,add_mul C,exp_add,mul_assoc K D]
      ring
    _ ≤ upperCost C' M := by
      apply mul_le_mul (le_add_of_nonneg_right (show 0 ≤ C+K*D by positivity))
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ha))
        (exp_pos _).le hC'.le

end Lorentz

theorem upperCost_mono {C D M : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D) (hM : 0 ≤ M) :
    upperCost C M ≤ upperCost D M :=
  mul_le_mul hCD (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD (by positivity)))
    (Real.exp_pos _).le (hC.trans hCD)

end RobustWave
