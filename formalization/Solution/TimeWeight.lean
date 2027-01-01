module

public import Solution.ModalWork

/-! A time cutoff with zero endpoint values and positive mass for the full-volume estimate. No smoothness of the potential is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

structure TimeWeight (s t : ℝ) where
  η : ℝ → ℝ
  smooth : ContDiff ℝ 1 η
  left : η s = 0
  right : η t = 0
  K : ℝ
  pos : 0 < K
  bound : ∀ r ∈ Icc s t, η r ^ 2 ≤ K ∧ deriv η r ^ 2 ≤ K
  mass : 0 < ∫ r in Icc s t, η r^2

theorem timeWeight_nonempty {s t : ℝ} (hst : s < t) : Nonempty (TimeWeight s t) := by
  let η : ℝ → ℝ := fun z ↦ (z-s)*(t-z)
  have hd : ContDiff ℝ 1 η :=
    (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
  have hc : Continuous (fun z ↦ η z^2 + deriv η z^2) :=
    (hd.continuous.pow 2).add ((hd.continuous_deriv le_rfl).pow 2)
  obtain ⟨M,hM⟩ := isCompact_Icc (a := s) (b := t) |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨η,hd,by simp [η],by simp [η],|M|+1,by positivity,fun z hz ↦ ?_,?_⟩
  · have hb : η z^2 + deriv η z^2 ≤ |M| + 1 :=
      (le_abs_self _).trans (by
        have hh := hM z hz
        rw [Real.norm_eq_abs] at hh
        exact hh.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hb,
      (le_add_of_nonneg_left (sq_nonneg _)).trans hb⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((show Continuous (fun z ↦ η z ^ 2) from hd.continuous.pow 2).intervalIntegrable _ _)
    (fun r hr ↦ ?_) hst
  exact pow_pos (mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)) _

def crossTerm (k a d x v f : ℝ) : ℝ :=
  2*a*d*x*v + a^2*(v*v + x*((1-k)*x-f))

theorem cross_lower {k a d K : ℝ} (hk : 1 ≤ k) (ha : a^2 ≤ K) (hd : d^2 ≤ K)
    (x v f : ℝ) :
    a^2*(k*x^2 + v^2) ≤ 2 * crossTerm k a d x v f + (7*K*k)*(x^2+f^2) := by
  have hp : 0 ≤ K := (sq_nonneg a).trans ha
  have hK : K ≤ K*k := le_mul_of_one_le_right hp hk
  have hm : a^2*k ≤ K*k := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hk)
  have hu : 3*k*a^2 + 4*d^2 ≤ 7*K*k := by linarith
  have hv : a^2 ≤ 7*K*k := by linarith
  refine le_trans (b := 2 * crossTerm k a d x v f +
    ((3*k*a^2 + 4*d^2)*x^2 + a^2*f^2)) ?_ ?_
  · unfold crossTerm
    linarith only [sq_nonneg (a*v + 2*d*x),sq_nonneg (a*(x-f)),sq_nonneg (a*x)]
  rw [mul_add (7*K*k)]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))

end RobustWave
