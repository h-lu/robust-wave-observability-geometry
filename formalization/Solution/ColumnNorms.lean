module

public import Solution.ChartOrbit

/-! All-order estimates for masked wave columns and for the sources before spatial localization. -/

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}


open Real
variable (C : Column D M T) (Y : Atlas B)
  {K : Set X} {b₀ : ℝ} {χ : X → ℝ}

def Column.gap (C : Column D M T) := margin T C.ρ
theorem Column.gap_pos : 0 < C.gap := margin_pos C.room.pos C.ρ
theorem Column.source_smooth (N : ℝ) : Reg (C.source Y N) :=
  C.aux.source_reg Y C.ρ C.c C.room.pos N _

theorem Column.compact_bounds (hχ : Nice χ)
    (hc : IsCompact K) (hs : K ⊆ (cₚ).source) (hb : b₀+b₀ ≤ M) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ t ∈ J b₀,
      SectionBound (d:=d) p K b₀ k (fixed χ * delayed t (C.wave Y N)) (N^(k+6)) ∧
      SectionBound (d:=d) p K b₀ k (delayed t (C.source Y N)) (N^(k+6)*exp (-C.gap*N)) := by
  obtain ⟨A,g,ha,hg,he,hv⟩ := C.aux.pair_op Y C.room.pos (0:Fin 1) k
  have hu := (train_bound C.room C.fits C.c hg.smooth).slice
    (F:=C.wave Y) ha hχ (he C.c C.ρ) hc hs hb
  have hr := (tail_bound C.room C.fits C.c hg.smooth).slice
    (F:=C.source Y) ha (show Nice 1 from contMDiff_const) (hv C.c C.ρ) hc hs hb
  filter_upwards [hu,hr] with N h₁ h₂ t ht
  exact ⟨by simpa only [mul_one] using h₁ t ht,
    by simpa only [show fixed (1:X → ℝ) = 1 from rfl,one_mul,Column.gap] using h₂ t ht⟩

end Recovery

end RobustWave
