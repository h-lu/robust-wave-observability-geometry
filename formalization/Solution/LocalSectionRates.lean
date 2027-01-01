module

public import Solution.NearSection

/-! Polynomial control of masked waves and rapid decay of their source on all nearby tracks. -/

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


def massField (p₀ : Fuel) : ℝ × X → ℝ := fun _ ↦ p₀.N^2+1

def qualified (R₁ : Scale ι) (p₁ : ι → Fuel) := ∀ k, ∀ᶠ i in R₁.l, (p₁ i).Good k

structure Rates (R₁ : Scale ι) (p₁ : ι → Fuel) : Prop where
  thin : Thin R₁
  finite : qualified R₁ p₁
  mass : Poly R₁ (fun i ↦ (p₁ i).N)
  decay : Rapid R₁ (fun i ↦ exp (-(p₁ i).l))

namespace Rates
variable (h : Rates R₁ p₁) (Y : ∀ i, P₀.Note (p₁ i))
include h

omit [T2Space X] in
theorem wave (hL : L ∈ P₀.grid.blocks) (hz : Z.limit ∈ P₀.Section L) :
    Jets Z 0 false (fun i ↦ fixed r * (Y i).f) := by
  apply near_section hz (fun i ↦ P₀.factor.fixed_reg.mul (Y i).reg)
  intro k
  exact ⟨_,Grade.plain (h.mass.pow (k+6)) W,(h.finite k).mono fun _ hi ↦
    (Y _).wave k hi L hL⟩

omit [T2Space X] in
theorem source (hL : L ∈ P₀.grid.blocks) (hz : Z.limit ∈ P₀.Section L) :
    Jets Z 0 true (fun i ↦ (Y i).e) := by
  apply near_section hz (fun i ↦ (Y i).smooth)
  intro k
  have ht := (h.mass.pow (k+6)).mul_rapid h.decay
  refine ⟨_,?_,(h.finite k).mono fun _ hi ↦ (Y _).tail k hi L hL⟩
  apply Grade.quick
  rw [normalized_zero]
  exact ht

theorem defect_bound (hL : L ∈ P₀.grid.blocks) (hz : Z.limit ∈ P₀.Section L) :
    Jets Z 0 false (fun i ↦ defect B (fixed r * (Y i).f) (massField (p₁ i)) - (Y i).e) := by
  apply Jets.sub _ (h.source Y hL hz).forget
  have hv := Jets.parameter Z (Grade.plain ((h.mass.pow 2).add (Poly.const R₁ 1)) W)
  exact (h.wave Y hL hz).residual hv P₀.body
end Rates

end Recovery.Compass.Plan

end RobustWave
