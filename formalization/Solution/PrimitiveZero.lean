module

public import Solution.CauchyData

/-! Bochner primitives separate time-dependent L² fields, using differentiation only in the open interval. Endpoints have zero Lebesgue measure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E}

theorem past_zero (hb : -b ≤ b) (hf : Integrable F (timeVol b))
    (h : ∀ t ∈ J b, past b F t = 0) : F =ᵐ[timeVol b] 0 := by
  have hi : IntervalIntegrable F volume (-b) b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hf
  have hder := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hb] at hder
  change F =ᵐ[volume.restrict (Icc (-b) b)] 0
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hder] with t ht hd
  have he : (fun _ : ℝ ↦ (0:E)) =ᶠ[𝓝 t] fun r ↦ ∫ a in (-b)..r, F a := by
    filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
    rw [intervalIntegral.integral_of_le hr.1.le,← integral_Icc_eq_integral_Ioc]
    exact (h r (Ioo_subset_Icc_self hr)).symm
  exact ((hd (Ioo_subset_Icc_self ht) _ (left_mem_Icc.mpr hb)).congr_of_eventuallyEq
    he).unique (hasDerivAt_const _ _)

end RobustWave
