module

public import Solution.WallDivision

/-! Ordinary and wall coordinates expressed directly on the physical field and its ambient quotient. -/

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
open Lorentz.Repair
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {z : ℝ × X} {a₁ b₁ u₁ : ℝ × X → ℝ} {t : ℝ}


def cutTime (a : ℝ × X → ℝ) (t : ℝ) := fun q ↦ a (t,q)
def page (p : X) (a : ℝ × X → ℝ) (t : ℝ) := view (d:=d) p (cutTime a t)
def ordinary (p : X) (a : ℝ × X → ℝ) (t : ℝ) (y : V) : Initial (d+1) :=
  initial (page p a t) (page p (dt a) t) y

variable {L : Directions (d+1) d}
def wallRead (p : X) (L : Directions (d+1) d) (P : Model (d+1)) (n : V)
    (a b : ℝ × X → ℝ) (t : ℝ) (y : V) : Trace d :=
  ((L.long (page p b t) y,-δ n (P.op (page p a t)) y),L.short (page p (dt b) t) y)

omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem dt_factor (r : X → ℝ) (ha : Reg a₁) : dt (fixed r*a₁) = fixed r * dt a₁ := by
  ext1 z
  exact ((time_hasDeriv ha z.1 z.2).const_mul (r z.2)).deriv

omit [MeasurableSpace X] [IsManifold Iₘ ∞ X] in
theorem page_factor (hR : ProfileAt r p y R) (t : ℝ) (ha : fixed r * a₁ = b₁) :
    R * page p a₁ t =ᶠ[𝓝 y] page p b₁ t := by
  subst b₁
  filter_upwards [hR.eq] with z hz
  rw [Pi.mul_apply,hz]
  rfl

omit [IsManifold Iₘ ∞ X] in
theorem dense_germ (hB : Admissible B) (hr : Factor B r) (hR : ProfileAt r p y R)
    (he : R * f =ᶠ[𝓝 y] R * g)
    (hf : ∀ᶠ w in 𝓝 y, ContinuousAt f w) (hg : ∀ᶠ w in 𝓝 y, ContinuousAt g w) :
    f =ᶠ[𝓝 y] g := by
  have ha : Agrees B p y f g := by
    apply Agrees.of_interior hR.target
    filter_upwards [he,hR.near] with u hu hh hi
    exact mul_left_cancel₀ (hh.eval.trans_ne (hr.inner _ hi).ne') hu
  filter_upwards [he,ha.same hB hr hR hf hg] with z hz hh
  by_cases h : R z = 0
  · exact hh h
  exact mul_left_cancel₀ h hz

omit [MeasurableSpace X] in
theorem page_reg (ha : Reg a₁) (h : y ∈ (cₚ).target) (t : ℝ) : SmAt (page p a₁ t) y :=
  view_smooth h (space_reg ha t)

variable {J : Straight R x}

theorem wall_eq (hB : Admissible B) (hr : Factor B r) (hR : ProfileAt r p y R) (hz : R y = 0)
    (hb : Reg b₁) (he : fixed r * b₁ = a₁) (n : V)
    (hn : δ n R y = -1) (t : ℝ) (hf : Sm f) (hg : Sm g)
    (hu : f =ᶠ[𝓝 y] page p a₁ t) (hv : g =ᶠ[𝓝 y] page p (dt a₁) t)
    (hj : R * J.divide f =ᶠ[𝓝 y] f) (hk : R * J.divide g =ᶠ[𝓝 y] g)
    (hm : R * secondPart P J f =ᶠ[𝓝 y] P.op f) :
    wallRead p L P n a₁ b₁ t y = trace L (stack P J f g) y := by
  have h₀ : page p b₁ t =ᶠ[𝓝 y] J.divide f := dense_germ hB hr hR
    ((page_factor hR t he).trans (hj.trans hu).symm)
    (hR.near.mono fun _ hh ↦ (page_reg hb hh.target t).continuousAt)
    (Eventually.of_forall fun _ ↦ (J.reg hf).continuous.continuousAt)
  have h₁ : page p (dt b₁) t =ᶠ[𝓝 y] J.divide g := dense_germ hB hr hR
    ((page_factor hR t ((dt_factor r hb).symm.trans (congrArg dt he))).trans (hk.trans hv).symm)
    (hR.near.mono fun _ hh ↦ (page_reg (dt_reg hb) hh.target t).continuousAt)
    (Eventually.of_forall fun _ ↦ (J.reg hg).continuous.continuousAt)
  refine Prod.ext (Prod.ext (L.long_germ h₀) ?_) (L.short_germ h₁)
  change -δ n (P.op (page p a₁ t)) y = secondPart P J f y
  rw [←(δ_germ (hm.trans (P.op_germ hu)) n).eq_of_nhds,δ_mul hR.reg
    (show Sm (secondPart P J f) from J.reg (P.op_reg hf))]
  simp [hz,hn]

end Recovery

end RobustWave
