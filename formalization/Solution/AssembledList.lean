module

public import Solution.LaunchMesh

/-! All local measured systems are controlled by a single collection of at most μ real columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan.Series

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
variable {D : Modes hB 1} {M T N α : ℝ} {j : ℕ}
variable (U : Series D Y M T P₀ j) {times : Finset ℝ}


variable {U}

theorem Prepared.complete (h : U.Prepared p₀ α times) : Complete h.family := by
  have hp := p₀.pos
  refine ⟨?_,?_,?_⟩
  · simpa only [Fintype.card_prod,Nat.cast_mul,Fintype.card_coe] using h.count
  · intro L hL z hz hr
    obtain ⟨Z,hZ,rfl,hu,t,ht⟩ := h.pick hL hz
    have hh := h.issued Z hZ
    have hc := h.clocks.1 t.property
    let e : Fin Z.entry.k → U.Indices × times := fun i ↦ (⟨⟨Z,hZ⟩,i⟩,t)
    have he : Function.Injective e := by intro i j eq; simpa [e] using eq
    exact include_matches (hh.hitFace hL hz hc hu ht hr) he (by positivity)
      (hh.face_eq hz hc hu)
  intro L hL z hz hr
  obtain ⟨Z,hZ,rfl,hu,t,ht⟩ := h.pick hL hz
  have hh := h.issued Z hZ
  have hc := h.clocks.1 t.property
  let e : Fin Z.entry.k → U.Indices × times := fun i ↦ (⟨⟨Z,hZ⟩,i⟩,t)
  have he : Function.Injective e := by intro i j eq; simpa [e] using eq
  exact include_matches (hh.hitAll hL hz hc hu ht hr) he (by positivity)
    (hh.all_eq hz hc hu)

theorem collection (P₀ : Plan B r) (D : Modes hB 1) (Y : Atlas B) (hj : 16 ≤ j) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ᶠ N : ℝ in atTop, ∃ p, Rung j α N p ∧ Nonempty (P₀.Collection p) := by
  let M := 1+P₀.b+P₀.b
  have hp := P₀.pos
  obtain ⟨T,hT⟩ := room_exists (show 1 ≤ M by unfold M;linarith)
  obtain ⟨U⟩ := series P₀ D Y j hT
  obtain ⟨α,hα,h₁,ha⟩ := U.common
  refine ⟨α,hα,h₁,?_⟩
  filter_upwards [U.prepare (by unfold M;linarith) hα ha hj,rungs hα h₁ j] with N hn hh
  obtain ⟨p,hp⟩ := hh
  obtain ⟨s,hs⟩ := hn p hp
  exact ⟨p,hp,hs.complete.realize⟩

end Recovery.Compass.Plan.Series

end RobustWave
