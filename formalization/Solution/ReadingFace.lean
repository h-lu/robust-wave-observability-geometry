module

public import Solution.ReadingTangent

/-! The division step on the closed physical side, with finite regularity of the input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable {L : Directions (d+1) d} {J : Straight R x}


structure Face (B : Body (d+1) X) (p : X) (r : X → ℝ) (P : Model (d+1))
    (L : Directions (d+1) d) (_ : Straight R x) : Prop where
  body : Admissible B
  factor : Factor B r
  profile : ProfileAt r p x R
  act : ∀ᶠ y in 𝓝 x, MatchesAt B p P y
  tangent : Tangent R x L

omit [IsManifold Iₘ ∞ X] in
theorem Agrees.same (h : Agrees B p x f g) (hB : Admissible B)
    (hr : Factor B r) (hp : ProfileAt r p x R)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) :
    Same R x f g := by
  filter_upwards [h.near,hp.near,hf,hg] with y hy he h₁ h₂ hz
  have hw := hr.zero (he.eval.symm.trans hz)
  have hh : IsClosed B.D := hB.2.2.2.1 ▸ isClosed_closure (s:=interior B.D)
  exact hy.eval hB (hh.closure_subset hw.1) h₁ h₂

namespace Face
variable (W : Face B p r P L J)
include W

omit [IsManifold Iₘ ∞ X] in
theorem wall : (cₚ).symm x ∈ frontier B.D :=
  W.factor.zero (W.profile.eval.symm.trans W.tangent.edge)

theorem same (hf : Agrees B p x f (view p a)) (ha : Nice a) (hc : Continuous f) :
    Same R x f (view p a) :=
  hf.same W.body W.factor W.profile (Eventually.of_forall fun _ ↦ hc.continuousAt)
    (W.profile.near.mono fun _ hy ↦ (view_smooth hy.target ha).continuousAt)

theorem divide (hf : Agrees B p x f (view p (r*a))) (ha : Nice a) (hc : ContDiff ℝ 1 f) :
    Agrees B p x (J.divide f) (view p a) := by
  have he := W.same hf (W.factor.reg.mul ha) hc.continuous
  apply Agrees.of_interior W.profile.target
  filter_upwards [restore_C1 J,hf.germ,W.profile.near,J.foot_tend.eventually he,
    J.foot_tend.eventually W.profile.near,J.vanishes] with y hy hg hp hh ht hz hi
  have h₀ : f (J.foot y) = 0 := by
    rw [hh hz,view,Function.comp_apply,Pi.mul_apply,← ht.eval,hz,zero_mul]
  have h₁ : R y ≠ 0 := (hp.eval.symm ▸ W.factor.inner _ hi : 0 < R y).ne'
  apply mul_left_cancel₀ h₁
  rw [hy _ hc,h₀,sub_zero,(hg hi).eq_of_nhds,hp.eval]
  rfl

theorem value (hf : Agrees B p x f (view p a)) (ha : Nice a) (hc : Continuous f) :
    f x = a ((cₚ).symm x) := (W.same hf ha hc).self_of_nhds W.tangent.edge

end Face

end Recovery

end RobustWave
