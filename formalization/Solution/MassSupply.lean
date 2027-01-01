module

public import Solution.MassSeparation

/-! Availability for all large real N with a fixed positive exponential rate at each required order. -/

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
variable {D : Modes hB 1} {M T N α : ℝ} {j : ℕ}


def Available (P₀ : Plan B r) (p : Fuel) := Slow p ∧ Nonempty (P₀.Collection p)

theorem supply (P₀ : Plan B r) (j : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ N : ℝ in atTop,
      ∃ p : Fuel, p.N = N ∧ p.l = a*N ∧ p.μ = exp (b*N) ∧ p.Good j ∧ P₀.Available p := by
  obtain ⟨D⟩ := modes_nonempty P₀.body 1
  obtain ⟨Y⟩ := atlas_exists P₀.body
  let k := max 16 j
  obtain ⟨a,ha,_,hh⟩ := Series.collection P₀ D Y (show 16 ≤ k from le_max_left ..)
  have hb := mul_pos (res_pos k) ha
  refine ⟨a,_,ha,hb,?_⟩
  filter_upwards [hh,large_pow hb 1 k] with N hn he
  obtain ⟨p,hp,hc⟩ := hn
  rw [one_mul,mul_assoc,←hp.amp] at he
  refine ⟨p,hp.mass,hp.level,by rw [hp.amp,mul_assoc],p.good_down hp.good (le_max_right ..),?_,hc⟩
  intro m hm
  rw [hp.mass]
  exact (pow_le_pow_right₀ hp.one (hp.orders hm)).trans he

end Recovery.Compass.Plan

end RobustWave
