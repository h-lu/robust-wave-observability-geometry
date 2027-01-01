module

public import Solution.ForcedWork

/-! Inhomogeneous growth from the actual left end. The forcing is bounded in L², uniformly in the dimension and spectral truncation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {ι : Type*} {b μ s t : ℝ} {κ a : ι → ℝ} {x v f : ι → ℝ → ℝ} {E R : ℝ → ℝ}
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)

theorem family_forced (hp : 1 ≤ μ) (hk : ∀ i, 1 ≤ κ i)
    (hw : ∀ i, a i ∈ Icc (0:ℝ) 1)
    (h : ∀ i, Oscillator b (κ i) (x i) (v i) (f i))
    (hc : ContinuousOn E (J b)) (hR : MemLp R 2 𝕞)
    (he : ∀ r ∈ J b, HasSum (fun i ↦ modeEnergy μ (a i) (κ i) (x i r) (v i r)) (E r))
    (hq : ∀ᵐ r ∂𝕞, ∃ Q, HasSum (fun i ↦ (μ^2*x i r - f i r)^2) Q ∧
      Q ≤ 8*μ^2*E r + 2*R r^2) (ht : t ∈ J b) :
    E t ≤ (E (-b) + 2 * l2 𝕞 R ^2) * Real.exp (9*μ*(t- -b)) := by
  have hμ := zero_lt_one.trans_le hp
  refine TauCeti.le_mul_exp_of_le_add_mul_integral hc (by positivity) ?_ _ ht
  intro r hr
  have h₁ := (hc.mono (J_sub (J_start hr) hr)).intervalIntegrable (μ := volume)
  have h₂ : IntervalIntegrable (fun z ↦ R z^2) volume (-b) r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hR.integrable_sq.mono_measure (prefix_measure_le hr))
  have hh : (∫ z in (-b)..r, R z^2) ≤ l2 𝕞 R ^ 2 := by
    rw [l2_sq hR,intervalIntegral.integral_of_le hr.1,← integral_Icc_eq_integral_Ioc]
    simp only [Real.norm_eq_abs,sq_abs]
    exact integral_mono_measure (prefix_measure_le hr) (.of_forall fun _ ↦ sq_nonneg _) hR.integrable_sq
  have hb := family_balance h he (J_start hr) hr hr.1
    ((h₁.const_mul (9*μ)).add (h₂.const_mul 2)) (by
      filter_upwards [hq,ae_restrict_mem measurableSet_Icc] with z hz hmem
      obtain ⟨Q,hQ,hb⟩ := hz
      exact forced_sum hp hk hw (he _ hmem) hQ hb (sq_nonneg _))
  erw [intervalIntegral.integral_add (h₁.const_mul _) (h₂.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hb
  linarith only [hh,(le_abs_self _).trans hb]

end RobustWave
