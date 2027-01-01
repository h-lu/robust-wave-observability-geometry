module

public import Solution.LocalAction

/-! The local shooting neighborhood and invariance of the geodesic equation on overlaps. -/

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


def tangentMapChart (p q : X) (a : Phase d) : Phase d :=
  (changeChart p q a.1, fderiv ℝ (changeChart p q) a.1 a.2)

namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


variable {q : X} {z₀ : Vec d} {A' : Flight B q y}
def Prepared (A : Flight B p x) (z₀ : Vec d) : Prop :=
  A.Good (z₀,0) ∧ (∀ᶠ a in 𝓝 (z₀,(0:Vec d)), A.aim (A.endMap a) = a) ∧
    ∀ᶠ b in 𝓝 (z₀,z₀), A.Close b

theorem Prepared.near (h : A.Prepared z₀) : ∀ᶠ u in 𝓝 z₀, A.Prepared u := by
  have h₁ : Tendsto (fun u : Vec d ↦ (u,(0:Vec d))) (𝓝 z₀) (𝓝 (z₀,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have h₂ : Tendsto (fun u : Vec d ↦ (u,u)) (𝓝 z₀) (𝓝 (z₀,z₀)) :=
    continuousAt_id.prodMk_nhds continuousAt_id
  exact (h₁.eventually h.1.near).and
    ((h₁.eventually h.2.1.eventually_nhds).and (h₂.eventually h.2.2.eventually_nhds))

theorem Prepared.aim (h : A.Prepared z₀) : A.aim (z₀,z₀) = (z₀,0) := by
  simpa only [h.1.diagonal] using h.2.1.self_of_nhds

theorem Prepared.tend (h : A.Prepared z₀) : Tendsto A.aim (𝓝 (z₀,z₀)) (𝓝 (z₀,0)) :=
  h.aim ▸ h.2.2.self_of_nhds.2.2.continuousAt.tendsto

theorem Prepared.still (h : A.Prepared z₀) (t : ℝ) : A.tr ((z₀,0),t) = (z₀,0) :=
  h.1.zero t

variable [IsManifold (Iₑ d) ∞ X]
omit [MeasurableSpace X] in
theorem lift_reg (h : a.1 ∈ (changeChart p q).source) : SmAt (tangentMapChart p q) a :=
  ((changeChart_smooth h).comp a contDiffAt_fst).prodMk
    ((((changeChart_smooth h).fderiv_right (m:=∞) (by simp)).comp a contDiffAt_fst).clm_apply
      contDiffAt_snd)

variable (hB : Admissible B)
include hB

theorem prepared (A : Flight B p x) : A.Prepared x :=
  ⟨A.origin,(A.aim_spec hB).2,A.close hB⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 70000 in
theorem Valid.overlap (h : A.Valid (a,t))
    (hp : A.pos (a,t) ∈ (changeChart p q).source) :
    HasDerivAt (fun s ↦ tangentMapChart p q (A.tr (a,s)))
      (spray B q (tangentMapChart p q (A.tr (a,t)))) t := by
  have hr := changeChart_smooth hp
  have h₁ := (hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h.point
  have h₂ := (((hr.fderiv_right (m:=∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t h.point).clm_apply h.speed
  simp only [Function.comp_apply,map_neg,hB.gamma_change hp,neg_add, ← add_assoc, add_neg_cancel, zero_add] at h₂
  exact h₁.prodMk h₂

end Flight

end Rays

end RobustWave
