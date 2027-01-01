module

public import Solution.LaunchNote

/-! Uniform control of the scalar losses after shifting to a nearby mesh time. -/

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
theorem Issued.lo (hL : Z.L ∈ P₀.grid.blocks) (hz : P₀.Includes Z.L q₀)
    (ht : t ∈ J P₀.b) (i : Fin (E₀).k) :
    |errAll D Y (A₀) p₀.N (q₀.1-t) ((C₀) q₀.2) ((E₀).Z i)| ≤ exp (-p₀.l/2) := by
  have hg := p₀.good_down h.rung.good h.grade
  have hh := (h.note i ht).tail 0 (p₀.good_down hg (by decide)) Z.L hL q₀ ⟨hz.1,hz.2.1⟩
  rw [errAll,abs_neg]
  exact tail_value hg hh

theorem Issued.hi (hL : Z.L ∈ P₀.grid.blocks) (hz : P₀.Includes Z.L q₀)
    (ht : t ∈ J P₀.b) (i : Fin (E₀).k) :
    |errFace D Y (A₀) p₀.N (q₀.1-t) ((C₀) q₀.2) ((E₀).Z i)| ≤ exp (-p₀.l/2) := by
  have hg := p₀.good_down h.rung.good h.grade
  have hh := (h.note i ht).tail 1 (p₀.good_down hg (by decide)) Z.L hL q₀ ⟨hz.1,hz.2.1⟩
  exact tail_normal hg (h.note i ht).smooth (Z.L.valid hz.2.1).1 hh _
    (h.good.normal q₀.2 hz.2.1)

theorem Issued.cost : (E₀).K * (E₀).H ≤ p₀.μ^2 :=
  h.good.cost.trans (h.rung.high.trans (le_self_pow₀ p₀.one (by decide)))

theorem Issued.paid {M a : ℝ} (hm : 0 ≤ M)
    (hs : p₀.μ^2 * (M * exp (-p₀.l/2)) ≤ 1) (ha : |a| ≤ exp (-p₀.l/2)) :
    ((E₀).k:ℝ)*(M * |a|) ≤ (E₀).δ :=
  scale_tick (h.good.size.trans h.rung.high) (E₀).dp (h.good.small.trans h.rung.high) hm hs ha

theorem Issued.can (hu : q₀.2 ∈ (E₀).U) :
    (A₀).Settled P₀.C P₀.s (E₀).H (E₀).δ p₀.N (length p₀) ((C₀) q₀.2) := by
  have hh := h.rung.fine (E₀).dp h.good.small
  exact (E₀).tune q₀.2 hu _ _ hh.2.1 hh.2.2

end Recovery.Compass.Plan.Launch

end RobustWave
