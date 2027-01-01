module

public import Solution.NormReading
public import Solution.JetCharts
public import Solution.ResidualLaws

/-! The interior of a compact chart block supplies a common neighborhood for the derivative tests. -/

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


def Section (P₀ : Plan B r) (L : ChartBlock B r) :=
  Ioo (-P₀.b) P₀.b ×ˢ interior L.K

section
omit [IsManifold Iₘ ∞ X] [T2Space X]
theorem section_open : IsOpen (P₀.Section L) := isOpen_Ioo.prod isOpen_interior

theorem section_at (P₀ : Plan B r) (ht : |q₀.1| < P₀.b) (hq : q₀.2 ∈ B.D) :
    ∃ L ∈ P₀.grid.blocks, q₀ ∈ P₀.Section L := by
  obtain ⟨L,hl,hk⟩ := P₀.grid.covers _ hq
  exact ⟨L,hl,abs_lt.mp ht,mem_interior_iff_mem_nhds.mpr hk⟩

theorem inside_section (hz : q₀ ∈ P₀.Section L) :
    q₀.2 ∈ (chartAt V L.guide.p).source := (L.valid (interior_subset hz.2)).1

end
omit [T2Space X] in
theorem near_section (hz : Z.limit ∈ P₀.Section L)
    (hf : ∀ i, Reg (F i))
    (hb : ∀ k : ℕ, ∃ u, Grade W 0 c u ∧
      ∀ᶠ i in R₁.l, SectionBound (d:=d) L.guide.p L.K P₀.b k (F i) (u i)) :
    Jets Z 0 c F := by
  let A := Z.chart (inside_section hz)
  have hh : A.smooth (fun i ↦ localField L.guide.p (F i)) := by
    filter_upwards [Z.tend.eventually (section_open.eventually_mem hz)] with i hi
    exact (decode_map ((chartAt _ _).map_source (inside_section hi))).comp (Local.of_reg (hf i))
  apply Jets.unChart (hp:=inside_section hz)
  apply norm_reading hh
  · filter_upwards [Z.tend.eventually (section_open.eventually_mem hz)] with i hi
    exact local_regular ((chartAt _ _).map_source (inside_section hi)) (hf i _)
  intro k
  obtain ⟨u,hu,he⟩ := hb k
  apply grade_mono hu
  filter_upwards [Z.tend.eventually (section_open.eventually_mem hz),he] with i hi hh
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hh _ ⟨Ioo_subset_Icc_self hi.1,interior_subset hi.2⟩).trans (le_abs_self _)

end Recovery.Compass.Plan

end RobustWave
