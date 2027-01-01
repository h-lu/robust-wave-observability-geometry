module

public import Solution.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Algebra of entire periodic real restrictions. The time functions use the prescribed period as a period, without minimality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace EntirePeriodic

theorem const (P a : ℝ) : EntirePeriodic (d := d) P (fun _ ↦ a) :=
  ⟨fun _ ↦ a,differentiable_const _,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

theorem add (hu : EntirePeriodic P U) (hv : EntirePeriodic P V) : EntirePeriodic P (U + V) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hu
  obtain ⟨G,hG,h₃,h₄⟩ := hv
  refine ⟨F+G,hF.add hG,fun t x ↦ ?_,fun z ↦ ?_⟩
  · simp only [Pi.add_apply,h₁,h₃,Complex.ofReal_add]
  simp only [Pi.add_apply,h₂ z,h₄ z]

theorem mul (hu : EntirePeriodic P U) (hv : EntirePeriodic P V) : EntirePeriodic P (U * V) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hu
  obtain ⟨G,hG,h₃,h₄⟩ := hv
  refine ⟨F*G,hF.mul hG,fun t x ↦ ?_,fun z ↦ ?_⟩
  · simp only [Pi.mul_apply,h₁,h₃,Complex.ofReal_mul]
  simp only [Pi.mul_apply,h₂ z,h₄ z]

theorem sin (hu : EntirePeriodic P U) : EntirePeriodic P (fun z ↦ Real.sin (U z)) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hu
  refine ⟨Complex.sin ∘ F,Complex.differentiable_sin.comp hF,fun t x ↦ ?_,fun z ↦ ?_⟩
  · rw [Function.comp_apply,h₁,Complex.ofReal_sin]
  rw [Function.comp_apply,h₂ z,Function.comp_apply]

theorem space (P : ℝ) (i : Fin d) : EntirePeriodic P (fun z : ℝ × Vec d ↦ z.2 i) :=
  ⟨fun z ↦ z.2 i,by fun_prop,fun _ _ ↦ rfl,fun _ ↦ rfl⟩

def rate (P : ℝ) := 2*Real.pi/P

theorem rate_mul (hp : 0 < P) : rate P * P = 2*Real.pi := div_mul_cancel₀ _ hp.ne'

theorem sin_time (hp : 0 < P) :
    EntirePeriodic (d := d) P (fun z ↦ Real.sin (rate P*z.1)) := by
  have he : (rate P : ℂ)*P = 2 * (Real.pi:ℂ) := by exact_mod_cast rate_mul hp
  refine ⟨fun z ↦ Complex.sin (rate P*z.1),Complex.differentiable_sin.comp
    ((differentiable_const _).mul differentiable_fst),fun _ _ ↦ ?_,fun z ↦ ?_⟩
  · simp
  simp only [mul_add,he,Complex.sin_add_two_pi]

theorem cos_time (hp : 0 < P) :
    EntirePeriodic (d := d) P (fun z ↦ Real.cos (rate P*z.1)) := by
  have he : (rate P : ℂ)*P = 2 * (Real.pi:ℂ) := by exact_mod_cast rate_mul hp
  refine ⟨fun z ↦ Complex.cos (rate P*z.1),Complex.differentiable_cos.comp
    ((differentiable_const _).mul differentiable_fst),fun _ _ ↦ ?_,fun z ↦ ?_⟩
  · simp
  simp only [mul_add,he,Complex.cos_add_two_pi]

theorem continuous (hu : EntirePeriodic P U) : Continuous U := by
  obtain ⟨F,hF,h₁,_⟩ := hu
  let e := fun z : ℝ × Vec d ↦ ((z.1:ℂ),fun i ↦ (z.2 i:ℂ))
  have he : Continuous e := by unfold e; fun_prop
  have hh : U = fun z ↦ (F (e z)).re := by
    ext ⟨t,x⟩
    simp [e,h₁]
  rw [hh]
  exact Complex.continuous_re.comp (hF.continuous.comp he)

end EntirePeriodic

end RobustWave
