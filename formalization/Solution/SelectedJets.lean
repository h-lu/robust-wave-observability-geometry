module

public import Solution.OuterThreshold

/-! The selected family on tests where the parameter constraints hold eventually. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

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
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]


variable {K : Set X} (S₀ : P₀.Selected s K)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem Selected.off (hp : p₀.Meets P₀.Available S₀.m) (hq : q₀.2 ∉ P₀.O) :
    S₀.field p₀ =ᶠ[𝓝 q₀] 0 := by
  obtain ⟨D,v,_,he⟩ := S₀.column _ hp
  rw [he]
  exact D.off v hq

theorem Rates.along (h : Rates R₁ p₁) {p₂ : ι → Fuel} (he : p₁ =ᶠ[R₁.l] p₂) :
    Rates R₁ p₂ := by
  refine ⟨h.thin,?_,h.mass.congr ?_,h.decay.congr ?_⟩
  · intro j
    filter_upwards [h.finite j,he] with i hi hh
    rwa [←hh]
  · exact he.mono fun _ hi ↦ congrArg Fuel.N hi
  exact he.mono fun _ hi ↦ congrArg (fun a ↦ exp (-a.l)) hi

theorem Selected.approx (h : Rates R₁ p₁)
    (ht : |Z.limit.1| < P₀.b) (hq : Z.limit.2 ∈ B.D)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2)
    (hu : Poly R₁ (fun i ↦ (p₁ i).μ))
    (hw : Grade W 1 false (Z.get (P₀.weight ∘ p₁)))
    (hv : ∀ᶠ i in R₁.l, (p₁ i).Meets P₀.Available S₀.m) :
    ApproxField B (fixed r) Z false (massField ∘ p₁) (S₀.field ∘ p₁) := by
  have := h.thin.live
  obtain ⟨i₀,hi₀⟩ := hv.exists
  let p₂ (i : ι) := if (p₁ i).Meets P₀.Available S₀.m then p₁ i else p₁ i₀
  have hp (i) : (p₂ i).Meets P₀.Available S₀.m := by
    unfold p₂; split
    · assumption
    exact hi₀
  have he : p₁ =ᶠ[R₁.l] p₂ := hv.mono fun i hi ↦ (ite_eq_left hi).symm
  choose D v hc hf using fun i ↦ S₀.column _ (hp i)
  have hm : Poly R₁ (fun i ↦ (p₂ i).μ) := hu.congr (he.mono fun _ h ↦ congrArg Fuel.μ h)
  have hw' : Grade W 1 false (Z.get (P₀.weight ∘ p₂)) :=
    hw.congr (he.mono fun i h ↦ congrArg (fun p ↦ P₀.weight p (Z.atPt i)) h)
  have hh := (h.along he).approx D ht hq hb hm
    (Eventually.of_forall fun i ↦ (hp i).2.1) hw' (Eventually.of_forall hc)
  have ha := hh.congr (H:=S₀.field ∘ p₁) (by
    filter_upwards [he] with i hi
    exact EventuallyEq.of_eq ((hf i).symm.trans (congrArg S₀.field hi.symm)))
  refine ⟨ha.field,ha.defect.congr ?_⟩
  filter_upwards [he] with i hi
  simp only [Function.comp_apply,hi]
  exact EventuallyEq.rfl

end Recovery.Compass.Plan

end RobustWave
