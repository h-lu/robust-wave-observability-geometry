module

public import Solution.LaunchPatch

/-! A fixed finite collection of adapted charts and a finite cover by localized launches on each chart. -/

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
open Dirichlet
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]
local notation "H₁" => Lp (Vec 1) 2 B.vol
variable {Y : Atlas B} {S : Set X} {w : Lp (Vec 1) 2 B.vol}
open Transmute
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {D : Modes hB 1} {T M N t : ℝ}
variable (D : Modes hB 1) (Y : Atlas B) (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p
open Select
variable {C : Pencil (d+1)} {φ : X → ℝ} {O : Set X} {η s : ℝ}


structure ChartBlock (B : Body (d+1) X) (r : X → ℝ) where
  guide : Compass B r
  K : Set X
  compact : IsCompact K
  valid : K ⊆ guide.zone

structure ChartList (B : Body (d+1) X) (r : X → ℝ) where
  blocks : Finset (ChartBlock B r)
  covers : ∀ q ∈ B.D, ∃ L ∈ blocks, L.K ∈ 𝓝 q

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem chart_list (hB : Admissible B) (hr : Factor B r) : Nonempty (ChartList B r) := by
  classical
  let := ChartedSpace.locallyCompactSpace (Vec (d+1)) X
  have hh : B.D ⊆ ⋃ L : ChartBlock B r, interior L.K := by
    intro q hq
    obtain ⟨U,rfl⟩ := compass hB hr hq
    obtain ⟨K,hK,hi,hz⟩ := exists_compact_subset U.open_zone U.center
    exact mem_iUnion.mpr ⟨⟨U,K,hK,hz⟩,hi⟩
  obtain ⟨s,hs⟩ := hB.2.1.elim_finite_subcover
    (fun L : ChartBlock B r ↦ interior L.K) (fun _ ↦ isOpen_interior) hh
  refine ⟨s,fun q hq ↦ ?_⟩
  obtain ⟨L,hl,he⟩ := mem_iUnion₂.mp (hs hq)
  exact ⟨L,hl,mem_interior_iff_mem_nhds.mp he⟩

structure Roster (D : Modes hB 1) (Y : Atlas B) (M T : ℝ) (L : ChartBlock B r)
    (C : Pencil (d+1)) (s : ℝ) (φ : X → ℝ) (O I : Set X) (η : ℝ) where
  group : Finset (Patch D Y M T L.guide C s φ O η)
  covers : ∀ q ∈ L.K, q ∈ B.D → q ∈ I → ∃ P ∈ group, q ∈ P.U

variable {I : Set X}
theorem roster (h : Room M T) (L : ChartBlock B r) (hC : Fitted C s)
    (hO : IsOpen O) (hI : IsClosed I) (hi : I ⊆ O)
    (hφ : Continuous φ) (hη : 0 < η) :
    Nonempty (Roster D Y M T L C s φ O I η) := by
  let U := Patch D Y M T L.guide C s φ O η
  have hh : L.K ∩ B.D ∩ I ⊆ ⋃ P : U, P.U := by
    intro q hq
    obtain ⟨P,hp⟩ := patch D Y L.guide h hC hO hφ hη hq.1.2 (L.valid hq.1.1) (hi hq.2)
    exact mem_iUnion.mpr ⟨P,hp⟩
  obtain ⟨u,hu⟩ := ((L.compact.inter_right hB.2.1.isClosed).inter_right hI).elim_finite_subcover
    (fun P : U ↦ P.U) (fun P ↦ P.ho) hh
  refine ⟨u,fun _ hq hd hI ↦ ?_⟩
  obtain ⟨P,hP,he⟩ := mem_iUnion₂.mp (hu ⟨⟨hq,hd⟩,hI⟩)
  exact ⟨P,hP,he⟩

end Recovery.Compass

end RobustWave
