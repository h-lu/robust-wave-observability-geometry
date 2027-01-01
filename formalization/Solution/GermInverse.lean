module

public import Solution.InitialDerivative
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-! Smooth inverse branches near a regular point, including both local identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Reverses (f : E → F) (a : E) (g : F → E) : Prop :=
  (∀ᶠ y in 𝓝 (f a), SmAt g y ∧ f (g y) = y) ∧ ∀ᶠ x in 𝓝 a, g (f x) = x

theorem inverse [CompleteSpace E] [CompleteSpace F] {f : E → F} {a : E}
    (hf : ∀ᶠ x in 𝓝 a, SmAt f x) (hd : Function.Bijective (fderiv ℝ f a)) :
    ∃ g, Reverses f a g := by
  obtain ⟨s,hs,ho,ha⟩ := _root_.mem_nhds_iff.mp hf
  have hc : ContDiffOn ℝ ∞ f s := fun x hx ↦ (show SmAt f x from hs hx).contDiffWithinAt
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ f a)
    (LinearMap.ker_eq_bot.mpr hd.1) (LinearMap.range_eq_top.mpr hd.2)
  obtain ⟨H,rfl,ha',-,hr⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hc ho ha
    (by simp) (e:=e) rfl
  exact ⟨H.symm, (H.open_target.eventually_mem (H.map_source ha')).mono fun y hy ↦
    ⟨hr.contDiffAt (H.open_target.mem_nhds hy),H.right_inv hy⟩,
    (H.open_source.eventually_mem ha').mono fun _ hx ↦ H.left_inv hx⟩

theorem Reverses.at_point {f : E → F} {a : E} {g : F → E} (h : Reverses f a g) :
    g (f a) = a := h.2.self_of_nhds

theorem Reverses.local {f : E → F} {a : E} {g : F → E} (h : Reverses f a g) :
    ∀ᶠ y in 𝓝 (f a), (f ∘ g =ᶠ[𝓝 y] id) ∧ SmAt g y :=
  h.1.eventually_nhds.mono fun _ hy ↦ ⟨hy.mono fun _ hu ↦ hu.2, hy.self_of_nhds.1⟩

end

end Rays

end RobustWave
