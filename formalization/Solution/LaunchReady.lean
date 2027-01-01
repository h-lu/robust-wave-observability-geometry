module

public import Solution.LaunchList

/-! All constraints for one spatial list eventually hold for every time translate and every good order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan.Launch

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
variable (Z : Launch D Y M T P₀ j)
local notation "A₀" => Z.L.guide
local notation "E₀" => Z.entry
local notation "C₀" => chartAt (Vec (d+1)) Z.L.guide.p


def Estimates (N : ℝ) (i : Fin (E₀).k) (k : ℕ) (L : ChartBlock B r) (t : ℝ) :=
  let C := (E₀).Z i
  SectionBound (d:=d) L.guide.p L.K P₀.b k (cutSpace (E₀).χ (C.wave Y N) t) (N^(k+6)) ∧
  SectionBound (d:=d) L.guide.p L.K P₀.b k (delayed t (C.source Y N)) (N^(k+6)*exp (-C.gap*N))

structure Ready (N : ℝ) : Prop where
  cost : (E₀).K * (E₀).H ≤ N
  small : (E₀).δ⁻¹ ≤ N
  size : ((E₀).k:ℝ) ≤ N
  normal : ∀ q ∈ Z.L.K, ‖(A₀).normal ((C₀) q)‖ ≤ N
  ctrl : ∀ t : ℝ, |t| ≤ (N^8)⁻¹ → ∀ z ∈ (E₀).U,
    Reaches D Y (A₀) (E₀).Z (E₀).K N t ((C₀) z)
  norms : ∀ i, ∀ k ≤ j, ∀ L ∈ P₀.grid.blocks, ∀ t ∈ J P₀.b, Z.Estimates N i k L t

theorem ready (hb : P₀.b+P₀.b ≤ M) : ∀ᶠ N : ℝ in atTop, Z.Ready N := by
  have hh (i : Fin (E₀).k) (k : Fin (j+1)) (L : P₀.grid.blocks) :
      ∀ᶠ N : ℝ in atTop, ∀ t ∈ J P₀.b, Z.Estimates N i k L.val t :=
    ((E₀).Z i).compact_bounds Y (E₀).reg L.val.compact
      (fun _ h ↦ (L.val.valid h).1) hb k
  have ht := eventually_all.mpr fun i ↦ eventually_all.mpr fun k ↦ eventually_all.mpr (hh i k)
  filter_upwards [eventually_ge_atTop ((E₀).K*(E₀).H),eventually_ge_atTop (E₀).δ⁻¹,
    eventually_ge_atTop ((E₀).k:ℝ),ChartBlock.frame_bound Z.L,(E₀).ctrl,ht] with
    N h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,h₃,h₄,h₅,fun i k hk L hL ↦ h₆ i ⟨k,Nat.lt_succ_of_le hk⟩ ⟨L,hL⟩⟩

end Recovery.Compass.Plan.Launch

end RobustWave
