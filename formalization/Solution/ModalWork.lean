module

public import Solution.IntegralPath

/-! Exact energy balance with arbitrary real shift and weight on a single mode. The source need only be in L². -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b k s t : ℝ} {x v f : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

def modeEnergy (μ w k x v : ℝ) := w * ((k-1+μ^2)*x^2 + v^2)
def modeWork (μ w x v f : ℝ) := w * (2*v*(μ^2*x-f))

namespace IntegralPath

theorem on_interval (h : IntegralPath b x v) (hs : s ∈ J b) (ht : t ∈ J b) :
    IntervalIntegrable v volume s t := by
  have hb := ht.1.trans ht.2
  apply (h.interval hb).mono_set
  rw [uIcc_of_le hb]
  exact J_sub hs ht

end IntegralPath

namespace Oscillator

theorem dx (h : Oscillator b k x v f) : IntegralPath b x v :=
  ⟨h.v_cont.integrableOn_compact isCompact_Icc,h.first⟩

theorem dv (h : Oscillator b k x v f) :
    IntegralPath b v (fun t ↦ (1-k) * x t - f t) := by
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have h₁ : Integrable (fun t ↦ (1-k)*x t) 𝕞 :=
    (show Integrable x 𝕞 from h.x_cont.integrableOn_compact isCompact_Icc).const_mul (1-k)
  have h₂ := h.source.integrable (by norm_num)
  refine ⟨h₁.sub h₂,fun t ht ↦ ?_⟩
  rw [h.second t ht,past,past,past,integral_sub (h₁.mono_measure (prefix_measure_le ht))
    (h₂.mono_measure (prefix_measure_le ht)),integral_const_mul]

theorem work_integrable (h : Oscillator b k x v f) (hs : s ∈ J b) (ht : t ∈ J b)
    (μ w : ℝ) : IntervalIntegrable (fun r ↦ modeWork μ w (x r) (v r) (f r)) volume s t := by
  have hx := (h.x_cont.mono (J_sub hs ht)).intervalIntegrable (μ := volume)
  have hv := h.v_cont.mono (J_sub hs ht)
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hb := ht.1.trans ht.2
  have hf : IntervalIntegrable f volume s t := by
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (f := f) hb).mpr
      (show IntegrableOn f (J b) volume from h.source.integrable (by norm_num))).mono_set
    rw [uIcc_of_le hb]
    exact J_sub hs ht
  exact (((hx.const_mul (μ^2)).sub hf).continuousOn_mul (continuousOn_const.mul hv)).const_mul w

theorem balance (h : Oscillator b k x v f) (hs : s ∈ J b) (ht : t ∈ J b) (μ w : ℝ) :
    modeEnergy μ w k (x t) (v t) - modeEnergy μ w k (x s) (v s) =
      ∫ r in s..t, modeWork μ w (x r) (v r) (f r) := by
  have hx := ((h.dx.on_interval hs ht).continuousOn_mul
    (continuousOn_const (c := (2:ℝ)) |>.fun_mul (h.x_cont.mono (J_sub hs ht))))
  have hv := ((h.dv.on_interval hs ht).continuousOn_mul
    (continuousOn_const (c := (2:ℝ)) |>.fun_mul (h.v_cont.mono (J_sub hs ht))))
  calc
    _ = w * ((k-1+μ^2)*(x t^2 - x s^2) + (v t^2 - v s^2)) := by unfold modeEnergy; ring
    _ = _ := by
      rw [← h.dx.square hs ht,← h.dv.square hs ht,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hx.const_mul _) hv,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro r _
      simp only [modeWork]
      ring

end Oscillator

end RobustWave
