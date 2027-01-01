module

public import Solution.WeightedCross

/-! Observation of a modal pair by displacement and source, uniformly down to the constant mode. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {b k s t : ℝ} {x v f : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)


theorem Oscillator.integral_weighted (h : Oscillator b k x v f)
    (hk : 1 ≤ k) (W : TimeWeight s t) (hs : s ∈ J b) (ht : t ∈ J b) (hst : s ≤ t)
    {z : ℝ → ℝ} (hz : ContinuousOn z (J b)) (he : ∀ r, v r ^2 = k*z r ^2) :
    (∫ r in Icc s t, W.η r^2*(x r^2+z r^2)) ≤
      7*W.K * ∫ r in Icc s t, (x r^2+f r^2) := by
  obtain ⟨hg,hz'⟩ := h.cross_zero W hs ht hst
  have sub : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
  have hi := (h.x_cont.pow 2).mono sub
  have hj := ((hz.pow 2).mono sub)
  have hl := ((W.smooth.continuous.pow 2).continuousOn.mul
    (hi.add hj)).integrableOn_compact (μ := volume) isCompact_Icc
  have hf : Integrable (fun r ↦ f r ^ 2) (volume.restrict (Icc s t)) :=
    h.source.integrable_sq.mono_measure (Measure.restrict_mono sub le_rfl)
  have hr := Integrable.add (hi.integrableOn_compact (μ := volume) isCompact_Icc) hf
  apply le_of_mul_le_mul_left _ (show 0 < k from zero_lt_one.trans_le hk)
  have haux := integral_add (Integrable.const_mul hg 2) (hr.const_mul (7*W.K*k))
  rw [integral_const_mul,integral_const_mul,hz',mul_zero,zero_add] at haux
  simp only [Pi.add_apply,Pi.pow_apply] at haux
  rw [← mul_assoc k,mul_comm k (7*W.K),← haux,← integral_const_mul]
  refine integral_mono_ae (Integrable.const_mul hl k)
    ((Integrable.const_mul hg 2).add (hr.const_mul _)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  convert! cross_lower hk (W.bound _ hr).1 (W.bound _ hr).2 (x r) (v r) (f r) using 1
  rw [he]
  ring

end RobustWave
