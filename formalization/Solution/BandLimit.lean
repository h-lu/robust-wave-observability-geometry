module

public import Solution.PhaseLimit
public import Solution.TrialScale
public import Solution.FiniteArea

/-! Bound-preserving approximation for both signs of the potential and every positive time period. The resulting sequence consists of jointly entire functions of all complex variables. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace EntirePeriodic

variable {Ω : Set (Vec d)}

theorem band_limit (hΩ : SmoothDomain Ω) (hp : 0 < P) (hM : 0 < M)
    (hθ : θ < 1) (hσ : σ = 1 ∨ σ = -1)
    (hv : ∀ x, Function.Periodic (fun t ↦ V (t,x)) P)
    (h : V ∈ band (flat Ω) b θ σ M) :
    ∃ W : ℕ → ℝ × Vec d → ℝ,
      (∀ j, W j ∈ band (flat Ω) b θ σ M ∧ EntirePeriodic P (W j)) ∧
      ∀ᵐ z ∂slab (flat Ω).vol b, Tendsto (fun j ↦ W j z) atTop (𝓝 (V z)) := by
  have := hΩ.volumeFacts.finite
  have := slab_finite (flat Ω).vol b
  have hl : θ*M < M := mul_lt_of_lt_one_left hM hθ
  let a := (θ*M+M)/2
  let c := (M-θ*M)/2
  let u := unwrap a c σ ∘ V
  have hu : AEStronglyMeasurable u (slab (flat Ω).vol b) := by
    have hc : Continuous (unwrap a c σ) := by unfold unwrap; fun_prop
    exact hc.comp_aestronglyMeasurable h.1
  have hper (x) : Function.Periodic (fun t ↦ u (t,x)) P := fun t ↦
    congrArg (unwrap a c σ) (hv x t)
  obtain ⟨W,hW,hw⟩ := ae_limit hp hper (isCompact_Icc.prod hΩ.volumeFacts.compact)
    (Lorentz.slab_mem hΩ.admissible b) hu
  refine ⟨fun j z ↦ wrap a c σ (W j z),fun j ↦ ?_,?_⟩
  · have he := wrap_entire a c σ (hW j)
    exact ⟨⟨he.continuous.aestronglyMeasurable,.of_forall fun z ↦
      wrap_bounds hl hσ (W j z)⟩,he⟩
  filter_upwards [hw,h.2] with z hz hz'
  have hc : Continuous (wrap a c σ) := by unfold wrap; fun_prop
  have he := (hc.tendsto _).comp hz
  rw [show wrap a c σ (u z) = V z from wrap_limit hl hσ hz'] at he
  exact he

end EntirePeriodic

end RobustWave
