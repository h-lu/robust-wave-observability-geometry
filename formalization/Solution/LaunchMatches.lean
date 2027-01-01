module

public import Solution.LaunchErrors

/-! Budgeted matching at all physical sites in a launch patch. -/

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
variable {Z} (h : Z.Issued (α:=α) p₀) {q₀ : ℝ × X}


include h

theorem Issued.hitFace (hL : Z.L ∈ P₀.grid.blocks) (hz : P₀.Includes Z.L q₀)
    (ht : t ∈ J P₀.b) (hu : q₀.2 ∈ (E₀).U) (hn : |q₀.1-t| ≤ (p₀.N^8)⁻¹)
    (hr : r q₀.2 = 0) :
    Screen.Matches (n:=d) (A₀).U.axis.axes P₀.C
      (synth fun i ↦ faceJet D Y (A₀) p₀.N (q₀.1-t) (length p₀) ((C₀) q₀.2) ((E₀).Z i))
      (p₀.μ^2) P₀.s := by
  have hy := Z.L.valid hz.2.1
  exact (h.can hu).face P₀.fit (E₀).dp hy.2 (by rw [(C₀).left_inv hy.1];exact hz.2.2.1)
    ((value hy).trans hr) (h.rung.fine (E₀).dp h.good.small).1 (h.good.ctrl _ hn _ hu)
    (E₀).kp.le (by positivity) h.cost (fun i ↦ h.paid (by positivity)
      (h.rung.wall_price (by have := h.grade; omega)) (h.hi hL hz ht i))

theorem Issued.hitAll (hL : Z.L ∈ P₀.grid.blocks) (hz : P₀.Includes Z.L q₀)
    (ht : t ∈ J P₀.b) (hu : q₀.2 ∈ (E₀).U) (hn : |q₀.1-t| ≤ (p₀.N^8)⁻¹)
    (hr : sufficient p₀ (r q₀.2)) :
    Screen.Matches (idSpace (d+1)) P₀.C
      (synth fun i ↦ allJet D Y (A₀) p₀.N (q₀.1-t) (length p₀) ((C₀) q₀.2) ((E₀).Z i))
      (loss p₀ (r q₀.2)) P₀.s := by
  have hy := Z.L.valid hz.2.1
  have hp : 0 ≤ loss p₀ (r q₀.2) := by unfold loss; positivity
  apply (h.can hu).full P₀.fit (E₀).dp (on_chart hy)
    (by rw [(C₀).left_inv hy.1];exact hz.2.2.1) ((value hy).trans_ne hr.1)
    (h.rung.fine (E₀).dp h.good.small).1 (h.good.ctrl _ hn _ hu) (E₀).kp.le hp
    _ (fun i ↦ h.paid hp hr.2 (h.lo hL hz ht i))
  rw [value hy,mul_right_comm]
  exact mul_le_mul_of_nonneg_right h.cost (by positivity)

end Recovery.Compass.Plan.Launch

end RobustWave
