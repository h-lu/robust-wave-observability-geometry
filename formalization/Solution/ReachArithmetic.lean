module

public import Solution.Statement

/-! Exponent bookkeeping for propagation. Local decay can be assigned any fixed rate by rescaling the Carleman parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Propagation
open Real

variable {σ s t C K c A x y R M : ℝ}

theorem exp_double (h : 1 ≤ t) (x : ℝ) :
    exp x + exp x ≤ exp (x+t) := by
  rw [exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 2 ≤ exp t by linarith [add_one_le_exp t]) (exp_pos x).le]

theorem double_up (h : 1 ≤ t) (x : ℝ) :
    exp (x*t) + exp (x*t) ≤ exp ((x+1)*t) := by
  simpa only [add_mul,one_mul] using exp_double h (x*t)

theorem double_down (h : 1 ≤ t) : exp (-(2*t)) + exp (-(2*t)) ≤ exp (-t) := by
  simpa only [show -(2*t)+t = -t by ring] using exp_double h (-(2*t))

theorem combine (hs : 1 ≤ s) (hc : 2*t ≤ c*s)
    (ht : 1 ≤ t) (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hy : y ≤ exp (K*((C+c)*s))*R + exp (-((C+c)*s))*A)
    (hx : x ≤ exp (C*s)*(y+R) + exp (-(c*s))*A) :
    x ≤ exp (((C+K*(C+c))+1)*s)*R + exp (-t)*A := by
  have h₁ : exp (C*s) * exp (-((C+c)*s)) = exp (-(c*s)) := by
    rw [← exp_add]; congr 1; ring
  have h₂ : exp (C*s) * exp (K*((C+c)*s)) = exp ((C+K*(C+c))*s) := by
    rw [← exp_add]; congr 1; ring
  have h₃ := double_up hs (C+K*(C+c))
  have h₄ : exp (C*s) ≤ exp ((C+K*(C+c))*s) := by
    rw [add_mul C]
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by rw [mul_assoc K,add_mul]; exact mul_nonneg hK (add_nonneg (mul_nonneg hC (by linarith)) (by linarith))))
  have h₅ := exp_le_exp.mpr (neg_le_neg hc)
  have hd : exp (-(c*s)) + exp (-(c*s)) ≤ exp (-t) :=
    (add_le_add h₅ h₅).trans (double_down ht)
  have hu : exp (C*s) * exp (K*((C+c)*s)) + exp (C*s) ≤ exp (((C+K*(C+c))+1)*s) := by
    rw [h₂]
    exact (add_le_add le_rfl h₄).trans h₃
  have hh := mul_le_mul_of_nonneg_left hy (exp_pos (C*s)).le
  rw [mul_add,← mul_assoc,← mul_assoc _ _ A,h₁] at hh
  linarith only [hx,hh,mul_le_mul_of_nonneg_right hd ha,mul_le_mul_of_nonneg_right hu hr]

theorem estimate_union (ht : 1 ≤ t) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hx : x ≤ exp (C*(2*t))*R + exp (-(2*t))*A)
    (hy : y ≤ exp (K*(2*t))*R + exp (-(2*t))*A) :
    x + y ≤ exp ((max (C*2) (K*2)+1)*t)*R + exp (-t)*A := by
  have hl (p : ℝ) (h : p*2 ≤ max (C*2) (K*2)) :
      exp (p*(2*t)) ≤ exp (max (C*2) (K*2)*t) :=
    exp_le_exp.mpr (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by linarith))
  have hu := (add_le_add (hl C (le_max_left _ _)) (hl K (le_max_right _ _))).trans
    (double_up ht _)
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hu hr,
    mul_le_mul_of_nonneg_right (double_down ht) ha]

end Propagation

end RobustWave
