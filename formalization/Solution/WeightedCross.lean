module

public import Solution.TimeWeight

/-! Endpoint-free identity for the time-weighted product of a modal position and its velocity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b k s t : ℝ} {x v f : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

theorem IntegralPath.hasDeriv_ae (h : IntegralPath b x v) (hs : s ∈ J b)
    (ht : t ∈ J b) (hst : s ≤ t) :
    ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt x (v r) r := by
  have h₀ := (h.ac hs ht).ae_differentiableAt
  rw [uIcc_of_le hst] at h₀
  have hp : (volume : Measure ℝ).restrict (Icc s t) ≤ 𝕞 :=
    Measure.restrict_mono (Icc_subset_Icc hs.1 ht.2) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae h₀,
    (h.deriv_ae (hs.1.trans hs.2)).filter_mono (ae_mono hp)] with z hz hd he
  exact he ▸ (hd hz).hasDerivAt

namespace Oscillator

theorem cross_zero (h : Oscillator b k x v f) (W : TimeWeight s t)
    (hs : s ∈ J b) (ht : t ∈ J b) (hst : s ≤ t) :
    let g r := crossTerm k (W.η r) (deriv W.η r) (x r) (v r) (f r)
    IntegrableOn g (Icc s t) ∧ (∫ r in Icc s t, g r) = 0 := by
  let u r := W.η r^2*(x r*v r)
  have hη : ContDiff ℝ 1 (fun r ↦ W.η r ^ 2) := W.smooth.pow 2
  have hu : AbsolutelyContinuousOnInterval u s t :=
    hη.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      ((h.dx.ac hs ht).fun_mul (h.dv.ac hs ht))
  have he : deriv u =ᵐ[volume.restrict (Icc s t)]
      (fun r ↦ crossTerm k (W.η r) (deriv W.η r) (x r) (v r) (f r)) := by
    filter_upwards [h.dx.hasDeriv_ae hs ht hst,h.dv.hasDeriv_ae hs ht hst] with r hr hr'
    have hd := (W.smooth.differentiable one_ne_zero r).hasDerivAt
    have hh := ((hd.fun_pow 2).fun_mul (hr.fun_mul hr')).deriv
    unfold u
    rw [hh,crossTerm]
    norm_num
    ring
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp hu.intervalIntegrable_deriv
  refine ⟨Integrable.congr hint he,?_⟩
  rw [← integral_congr_ae he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst,
    hu.integral_deriv_eq_sub]
  simp [u,W.left,W.right]

end Oscillator

end RobustWave
