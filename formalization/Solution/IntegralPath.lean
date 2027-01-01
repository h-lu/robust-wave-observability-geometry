module

public import Solution.ModalEquations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Primitive identities for real paths on closed intervals. The velocity derivative is only required almost everywhere. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b k s t : ℝ} {x v f : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

structure IntegralPath (b : ℝ) (x v : ℝ → ℝ) : Prop where
  integrable : Integrable v (Measure.restrict (volume : Measure ℝ) (J b))
  increment : ∀ t ∈ J b, x t - x (-b) = past b v t

theorem J_start (ht : t ∈ J b) : -b ∈ J b := left_mem_Icc.mpr (ht.1.trans ht.2)

theorem J_sub (hs : s ∈ J b) (ht : t ∈ J b) : uIcc s t ⊆ J b :=
  uIcc_subset_Icc hs ht

namespace IntegralPath

theorem interval (h : IntegralPath b x v) (hb : -b ≤ b) :
    IntervalIntegrable v volume (-b) b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr h.integrable

theorem repr (h : IntegralPath b x v) (ht : t ∈ J b) :
    x t = x (-b) + ∫ r in (-b)..t, v r := by
  rw [add_comm,← sub_eq_iff_eq_add,h.increment t ht,past,integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht.1]

theorem ac (h : IntegralPath b x v) (hs : s ∈ J b) (ht : t ∈ J b) :
    AbsolutelyContinuousOnInterval x s t := by
  have hb := ht.1.trans ht.2
  have hc : AbsolutelyContinuousOnInterval (fun _ ↦ x (-b)) (-b) b :=
    (contDiffOn_const (n := 1)).absolutelyContinuousOnInterval
  have hv := (h.interval hb).absolutelyContinuousOnInterval_intervalIntegral
    (c := -b) (by simp)
  apply (hc.add hv).mono (show uIcc s t ⊆ uIcc (-b) b by
    rw [uIcc_of_le hb]; exact J_sub hs ht) |>.congr
  exact fun _ hr ↦ (h.repr (J_sub hs ht hr)).symm

theorem deriv_ae (h : IntegralPath b x v) (hb : -b ≤ b) : deriv x =ᵐ[𝕞] v := by
  have hder := (h.interval hb).ae_hasDerivAt_integral
  rw [uIcc_of_le hb] at hder
  change deriv x =ᵐ[volume.restrict (Icc (-b) b)] v
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hder] with t ht hd
  have he : x =ᶠ[𝓝 t] fun r ↦ x (-b) + ∫ a in (-b)..r, v a :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hr ↦ h.repr (Ioo_subset_Icc_self hr)
  exact (((hd (Ioo_subset_Icc_self ht) _ (left_mem_Icc.mpr hb)).const_add _).congr_of_eventuallyEq
    he).deriv

theorem square (h : IntegralPath b x v) (hs : s ∈ J b) (ht : t ∈ J b) :
    (∫ r in s..t, 2 * x r * v r) = x t^2 - x s^2 := by
  have ha := h.ac hs ht
  rw [sq,sq,← ha.integral_deriv_mul_eq_sub ha]
  apply intervalIntegral.integral_congr_ae
  have hd := ae_restrict_iff' measurableSet_Icc |>.mp (h.deriv_ae (ht.1.trans ht.2))
  filter_upwards [hd] with r hr hr'
  rw [hr (J_sub hs ht (uIoc_subset_uIcc hr'))]
  ring

end IntegralPath

end RobustWave
