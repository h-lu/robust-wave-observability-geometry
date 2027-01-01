module

public import Solution.LaunchScale

/-! Simultaneous availability of all patches at all times of the chosen mesh. -/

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


structure Prepared (p₀ : Fuel) (α : ℝ) (times : Finset ℝ) : Prop where
  issued : ∀ Z ∈ U.group, Z.Issued (α:=α) p₀
  clocks : Mesh (J P₀.b) (p₀.N^8)⁻¹ times
  count : (Fintype.card U.Indices:ℝ) * times.card ≤ p₀.μ

theorem prepare (hb : P₀.b+P₀.b ≤ M) (hα : 0 < α) (ha : ∀ i, α ≤ U.rate i)
    (hj : 16 ≤ j) :
    ∀ᶠ N : ℝ in atTop, ∀ p, Rung j α N p → ∃ times, U.Prepared p α times := by
  have hh := eventually_all.mpr fun Z : U.group ↦ Z.val.ready hb
  filter_upwards [hh,large_pow (mul_pos (res_pos j) hα) (Fintype.card U.Indices*(3*(P₀.b+1))) 8]
    with N hn ht p hp
  obtain ⟨s,hs,hc⟩ := clock_mesh P₀.pos hp.one
  refine ⟨s,fun Z hz ↦ ⟨?_,hj,?_,fun i ↦ ha ⟨⟨Z,hz⟩,i⟩⟩,?_,?_⟩
  · rw [hp.mass];exact hp
  · rw [hp.mass];exact hn ⟨Z,hz⟩
  · rw [hp.mass];exact hs
  rw [hp.amp,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans
    (by rwa [←mul_assoc])

variable {U} (h : U.Prepared p₀ α times)

def Prepared.family (h : U.Prepared p₀ α times) (i : U.Indices × times) :=
  (h.issued _ i.1.1.property).note i.1.2 (h.clocks.1 i.2.property)

include h
theorem Prepared.pick (hL : L ∈ P₀.grid.blocks) (hz : P₀.Includes L q₀) :
    ∃ Z ∈ U.group, Z.L = L ∧ q₀.2 ∈ Z.entry.U ∧
      ∃ t : times, |q₀.1-t.val| ≤ (p₀.N^8)⁻¹ := by
  obtain ⟨Z,hZ,he,hu⟩ := U.covers L hL _ hz
  obtain ⟨t,ht,hn⟩ := h.clocks.2.2 q₀.1 hz.1
  exact ⟨Z,hZ,he,hu,⟨t,ht⟩,by rwa [Real.dist_eq] at hn⟩

end Recovery.Compass.Plan.Series

end RobustWave
