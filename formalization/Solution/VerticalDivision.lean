module

public import Solution.SceneTrace

/-! Smooth divided differences in a real parameter and the derivative at zero displacement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Vertical

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E × ℝ → ℝ} {s : ℝ}


open Divide

def fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Fiber (E × ℝ) :=
  ⟨ContinuousLinearMap.snd ℝ E ℝ,0,(0,1),rfl⟩

def sec (f : E × ℝ → ℝ) := (fiber E).quotient f

theorem sec_reg (hf : Sm f) : Sm (sec f) := (fiber E).quotient_reg hf

theorem height (x : E) (s : ℝ) : (fiber E).height (x,s) = s := by
  simp [fiber,Fiber.height]

theorem base (x : E) (s : ℝ) : (fiber E).point ((x,s),0) = (x,0) := by
  rw [Fiber.point,height]
  simp [fiber,Prod.smul_mk,Prod.mk_add_mk]

theorem sec_eq (hf : Sm f) (x : E) (s : ℝ) :
    s * sec f (x,s) = f (x,s) - f (x,0) := by
  simpa only [height,base,sec] using (fiber E).fundamental hf (x,s)

theorem sec_zero (hf : Sm f) (x : E) :
    sec f (x,0) = δ (0,1) f (x,0) := by
  have hl : (fiber E).height (x,0) = 0 := height _ _
  simp [sec,Fiber.quotient,Fiber.mean,av,Fiber.layer,(fiber E).stay hl,Measure.real]
  rfl

theorem last_deriv (hf : Sm f) (x : E) (s : ℝ) :
    HasDerivAt (fun t ↦ f (x,t)) (δ (0,1) f (x,s)) s :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const ..).prodMk (hasDerivAt_id' s))

theorem sec_deriv (hf : Sm f) (x : E) (s : ℝ) :
    δ (0,1) f (x,s) = sec f (x,s) + s * δ (0,1) (sec f) (x,s) := by
  have h := (hasDerivAt_id' s).mul (last_deriv (sec_reg hf) x s)
  have h' := (last_deriv hf x s).sub_const (f (x,0))
  rw [one_mul] at h
  exact h'.unique (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (sec_eq hf x _).symm))

theorem sec_sec_zero (hf : Sm f) (x : E) :
    sec (sec f) (x,0) = δ (0,1) (δ (0,1) f) (x,0) / 2 := by
  have hs := sec_reg hf
  have h := (last_deriv hs x 0).add ((hasDerivAt_id' 0).mul
    (last_deriv (δ_reg hs (0,1)) x 0))
  have he := (last_deriv (δ_reg hf (0,1)) x 0).unique
    (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ sec_deriv hf x _))
  rw [sec_zero hs,he]
  ring

end Rays.Vertical

end RobustWave
