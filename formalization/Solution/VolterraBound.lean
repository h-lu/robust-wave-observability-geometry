module

public import Solution.ForcedSystem

/-! A weighted sup norm contraction estimate for the retarded solution with zero initial data. The integrating factor works for every finite nonnegative M. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b t M D : ℝ} {e : ℝ → ℝ}

def weight (M t : ℝ) := Real.exp ((9/2+4*M^2)*t)

theorem weight_cont (M : ℝ) : Continuous (weight M) := by unfold weight; fun_prop
theorem weight_pos (M t : ℝ) : 0 < weight M t := Real.exp_pos _

theorem weight_deriv (M D t : ℝ) :
    HasDerivAt (fun r ↦ (weight M r * D / 2)^2)
      (9*(weight M t * D / 2)^2 + 2*(M * (weight M t * D))^2) t := by
  have h := (((((hasDerivAt_id' t).const_mul (9/2+4*M^2)).exp).mul_const D).div_const 2).pow 2
  convert! h using 1
  unfold weight
  ring

theorem volterra_bound (hc : ContinuousOn e (J b))
    (h : ∀ t ∈ J b, e t ≤ ∫ r in (-b)..t, 9*e r + 2*(M*(weight M r*D))^2)
    (ht : t ∈ J b) : e t ≤ (weight M t * D / 2)^2 := by
  let g := fun r ↦ (weight M r * D / 2)^2
  have hg : Continuous g := by unfold g; exact (((weight_cont _).mul continuous_const).div_const _).pow _
  have h₁ (t : ℝ) (ht : t ∈ J b) :
      (e-g) t ≤ 0 + 9 * ∫ r in (-b)..t, (e-g) r := by
    have hi : IntervalIntegrable (fun r ↦ 9*e r + 2*(M*(weight M r*D))^2) volume (-b) t := by
      have hw := weight_cont M
      have hh : ContinuousOn (fun r ↦ 9*e r + 2*(M*(weight M r*D))^2) (J b) := by fun_prop
      exact (hh.mono (J_sub (J_start ht) ht)).intervalIntegrable
    have hj : IntervalIntegrable (fun r ↦ 9*g r + 2*(M*(weight M r*D))^2) volume (-b) t := by
      have hw := weight_cont M
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ weight_deriv M D r) hj
    have he : 9 * (∫ r in (-b)..t, (e-g) r) =
        (∫ r in (-b)..t, 9*e r + 2*(M*(weight M r*D))^2) -
        (∫ r in (-b)..t, 9*g r + 2*(M*(weight M r*D))^2) := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hj]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [Pi.sub_apply]
      ring
    rw [he,hid,Pi.sub_apply]
    unfold g
    linarith only [h t ht,sq_nonneg (weight M (-b) * D / 2)]
  exact sub_nonpos.mp (show (e-g) t ≤ 0 from by
    simpa only [zero_mul] using TauCeti.le_mul_exp_of_le_add_mul_integral
      (hc.sub hg.continuousOn) (by norm_num) h₁ t ht)

end RobustWave
