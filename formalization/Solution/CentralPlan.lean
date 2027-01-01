module

public import Solution.DelaySample
public import Solution.BandParameter
public import Solution.TangentControl

/-! Fixed spatial geometry and finite-order requirements for the stationary central construction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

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


structure Plan (B : Body (d+1) X) (r : X → ℝ) where
  body : Admissible B
  factor : Factor B r
  grid : ChartList B r
  b : ℝ
  pos : 0 < b
  C : Pencil (d+1)
  s : ℝ
  fit : Fitted C s
  φ : X → ℝ
  reg : Nice φ
  O : Set X
  I : Set X
  openO : IsOpen O
  closedI : IsClosed I
  nested : I ⊆ O

namespace Plan
variable (P : Plan B r)

def weight (p : Fuel) (z : ℝ × X) := exp (p.l*P.φ z.2)
def ratio (p : Fuel) (a : ℝ) (z : ℝ × X) := exp (p.l*a) * (P.weight p z)⁻¹

structure Note (P : Plan B r) (p₀ : Fuel) where
  a : ℝ
  f : ℝ × X → ℝ
  e : ℝ × X → ℝ
  reg : Reg f
  smooth : Reg e
  wall : Equation B p₀.N (fixed r * f) e
  support : ∀ z, ¬ f =ᶠ[𝓝 z] 0 → z.2 ∈ P.O ∧ P.ratio p₀ a z ≤ p₀.μ
  wave : ∀ k : ℕ, p₀.Good k → ∀ L ∈ P.grid.blocks,
    SectionBound (d:=d) L.guide.p L.K P.b k (fixed r * f) (p₀.N^(k+6))
  tail : ∀ k : ℕ, p₀.Good k → ∀ L ∈ P.grid.blocks,
    SectionBound (d:=d) L.guide.p L.K P.b k e (p₀.N^(k+6)*exp (-p₀.l))

def length (p : Fuel) := (p.μ^2)⁻¹
def loss (p : Fuel) (a : ℝ) := p.μ^2 * (1+(|a|^15)⁻¹)
def sufficient (p : Fuel) (a : ℝ) :=
  a ≠ 0 ∧ p.μ^2 * (loss p a * exp (-p.l/2)) ≤ 1

variable {P}
namespace Note
variable (Z : P.Note p₀)

def all (L : ChartBlock B r) (z : ℝ × X) :=
  L.guide.U.full.sample (length p₀) (P.ratio p₀ Z.a z)
    (localField L.guide.p (fixed r * Z.f)) (coord L.guide.p z)
def face (L : ChartBlock B r) (z : ℝ × X) : Select.Jet d :=
  L.guide.U.face.sample (length p₀) (P.ratio p₀ Z.a z)
    (localField L.guide.p Z.f) (coord L.guide.p z)

end Note

def Includes (P : Plan B r) (L : ChartBlock B r) (z : ℝ × X) :=
  z.1 ∈ J P.b ∧ z.2 ∈ L.K ∧ z.2 ∈ B.D ∧ z.2 ∈ P.I

structure Collection (P : Plan B r) (p₀ : Fuel) where
  keys : Finset ℕ
  note : ℕ → P.Note p₀
  count : (keys.card:ℝ) ≤ p₀.μ
  face : ∀ L ∈ P.grid.blocks, ∀ z, P.Includes L z → r z.2 = 0 →
    Screen.Matches (n:=d) L.guide.U.axis.axes P.C
      (synth fun i : keys ↦ (note i).face L z) (p₀.μ^5 * p₀.μ^2) P.s
  full : ∀ L ∈ P.grid.blocks, ∀ z, P.Includes L z → sufficient p₀ (r z.2) →
    Screen.Matches (idSpace (d+1)) P.C
      (synth fun i : keys ↦ (note i).all L z) (p₀.μ^5 * loss p₀ (r z.2)) P.s

end Plan

end Recovery.Compass

end RobustWave
