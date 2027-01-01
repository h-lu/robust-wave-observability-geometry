module

public import Solution.TailLoss

/-! A finite list of spatial launches and a common strictly positive decay rate. -/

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


structure Launch (D : Modes hB 1) (Y : Atlas B) (M T : ℝ) (P₀ : Plan B r) (j : ℕ) where
  L : ChartBlock B r
  entry : Patch D Y M T L.guide P₀.C P₀.s P₀.φ P₀.O (resolution j)

structure Series (D : Modes hB 1) (Y : Atlas B) (M T : ℝ) (P₀ : Plan B r) (j : ℕ) where
  group : Finset (Launch D Y M T P₀ j)
  covers : ∀ L ∈ P₀.grid.blocks, ∀ z, P₀.Includes L z →
    ∃ Z ∈ group, Z.L = L ∧ z.2 ∈ Z.entry.U

theorem series (P₀ : Plan B r) (D : Modes hB 1) (Y : Atlas B) (j : ℕ)
    (h : Room M T) : Nonempty (Series D Y M T P₀ j) := by
  let U := fun L : ChartBlock B r ↦ (roster D Y h L P₀.fit P₀.openO P₀.closedI P₀.nested
    P₀.reg.continuous (res_pos j)).some
  let sets := fun L ↦ (U L).group.image (fun P ↦ Launch.mk L P)
  refine ⟨P₀.grid.blocks.biUnion sets,fun L hl z hz ↦ ?_⟩
  obtain ⟨P,hp,he⟩ := (U L).covers _ hz.2.1 hz.2.2.1 hz.2.2.2
  exact ⟨⟨L,P⟩,Finset.mem_biUnion.mpr ⟨L,hl,Finset.mem_image.mpr ⟨P,hp,rfl⟩⟩,rfl,he⟩

abbrev Series.Indices (U : Series D Y M T P₀ j) := Σ Z : U.group, Fin Z.val.entry.k
def Series.rate (U : Series D Y M T P₀ j) (i : U.Indices) := (i.1.val.entry.Z i.2).gap

theorem Series.common (U : Series D Y M T P₀ j) :
    ∃ α, 0 < α ∧ α ≤ 1 ∧ ∀ i, α ≤ U.rate i := by
  let A := insert 1 (Finset.univ.image U.rate)
  have ha : A.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  refine ⟨A.min' ha,?_,Finset.min'_le _ _ (Finset.mem_insert_self ..),fun i ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.mp (A.min'_mem ha) with h|h
  · rw [h]; norm_num
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
  rw [←he]
  exact Column.gap_pos _

end Recovery.Compass.Plan

end RobustWave
