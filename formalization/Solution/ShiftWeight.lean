module

public import Solution.PushLap

/-! Uniform control of the chart coefficients on the compact region where the localized Laplacian is supported. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

namespace Plateau
variable (R : Plateau C)

def shiftFactor (y : V) :=
  (1 + lapWeight B C.P.p C.P.e.symm (C.P.e y)) * (7 * twoJetNorm R.θ y)

omit [T2Space X] [BorelSpace X] in
theorem shiftFactor_bound (hB : Admissible B) :
    ∃ M : ℝ, 0 < M ∧ ∀ y ∈ C.K, R.shiftFactor y ≤ M := by
  have hc : ContinuousOn R.shiftFactor C.K := by
    intro y hy
    have h := lapWeight_cont hB (C.P.to_chart (C.loc hy))
      (C.P.regS _ (C.P.e.map_source (C.loc hy)))
    exact (continuousAt_const.add (h.comp (C.P.regE _ (C.loc hy)).continuousAt) |>.mul
      (continuousAt_const.mul (twoJetNorm_cont R.reg).continuousAt)).continuousWithinAt
  obtain ⟨M,h⟩ := C.compact.exists_bound_of_continuousOn hc
  refine ⟨|M|+1,by positivity,fun y hy ↦ ?_⟩
  have h' := h _ hy
  rw [Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans (h'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

omit [BorelSpace X] in
theorem push_estimate (hB : Admissible B) (hy : y ∈ C.K) (hf : ContDiff ℝ ∞ f) :
    ‖(R.push f - lap B (R.push f)) (C.P.ψ y)‖ ≤ R.shiftFactor y * twoJetNorm f y := by
  have h := C.loc hy
  have hh := chartLap_estimate B C.P.p ((R.reg.mul hf).contDiffAt.of_le (by simp))
    ((C.P.regS _ (C.P.e.map_source h)).of_le (by simp))
  rw [C.P.e.left_inv h] at hh
  rw [Pi.sub_apply,R.push_lap hB h hf,R.on_patch h]
  refine (norm_sub_le _ _).trans ?_
  have hv := twoJetNorm_value (R.θ * f) y
  refine (add_le_add hv hh).trans ?_
  change twoJetNorm (R.θ*f) y + lapWeight B C.P.p C.P.e.symm (C.P.e y) *
    twoJetNorm (R.θ*f) y ≤ _
  rw [← one_add_mul,shiftFactor,mul_assoc]
  exact mul_le_mul_of_nonneg_left (twoJetNorm_mul R.reg hf _)
    (add_nonneg zero_le_one (lapWeight_nonneg _ _ _ _))

end Plateau

end RobustWave
