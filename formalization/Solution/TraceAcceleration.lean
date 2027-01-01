module

public import Solution.TraceInverse

/-! The signed geodesic acceleration gives the second derivative of any smooth test face. -/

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

open Waves Layer
namespace Optics
variable {z : Site d} {ρ : Vec d → ℝ} {σ : ℝ} {L : Lens B p z.2 v ρ σ} {T : Tube d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B) (H : Fit L T)
include hB H

theorem Fit.source_velocity :
    HasDerivAt (fun s ↦ T.flow ((v,z),s)) (nullV (L.velocity (v,z.2))) 0 := by
  rw [Lens.velocity,L.info_zero hB]
  exact (H.velocity hB).self_of_nhds

theorem Fit.acceleration (f : Site d → ℝ) (hf : Sm f) :
    δ (0,1) (δ (0,1) (f ∘ T.flow)) ((v,z),0) =
      TestValue B p z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z) (L.velocity (v,z.2)) := by
  let V := fun s ↦ nullV (L.speed (v,z.2,s))
  let P := fun s ↦ T.flow ((v,z),s)
  have he : P 0 = z := H.initial.self_of_nhds
  have hv : V 0 = nullV (L.velocity (v,z.2)) := by rw [Lens.velocity,L.info_zero hB]
  have hacc : HasDerivAt V (-kick B p z.2 (L.velocity (v,z.2))) 0 := by
    rw [Lens.velocity,L.info_zero hB]
    have ha := (L.travel hB).self_of_nhds.2
    dsimp only at ha
    rw [L.pos_zero] at ha
    simpa only [V,nullV,kick,Prod.neg_mk,neg_zero] using! (hasDerivAt_const (0:ℝ) 1).prodMk ha
  have hvel : HasDerivAt P (nullV (L.velocity (v,z.2))) 0 := H.source_velocity hB
  have hdf := ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (P 0)).hasFDerivAt
  have h := (hdf.comp_hasDerivAt 0 hvel).clm_apply hacc
  have ht : Tendsto (fun s : ℝ ↦ ((v,z),s)) (𝓝 0) (𝓝 ((v,z),(0:ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hd : (fun t ↦ δ (0,1) (f ∘ T.flow) ((v,z),t)) =ᶠ[𝓝 0]
      fun t ↦ (fderiv ℝ f (P t)) (V t) := by
    filter_upwards [ht.eventually (H.velocity hB)] with t hr
    exact (Vertical.last_deriv (hf.comp T.flow_reg) _ _).unique
      ((hf.differentiable (by simp) (P t)).hasFDerivAt.comp_hasDerivAt _ hr)
  have hu := (Vertical.line (hf.comp T.flow_reg) (v,z) 0).unique
    (h.congr_of_eventuallyEq hd)
  simpa only [Function.comp_apply,he,hv,map_neg,sub_eq_add_neg,TestValue] using hu

end Optics

end Rays

end RobustWave
