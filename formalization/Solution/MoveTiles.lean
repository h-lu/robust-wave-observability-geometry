module

public import Solution.StepContinuity

/-! Finite compact spatial patches for the two-sided moves, allowing overlapping chart choices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart


structure Tile (B : Body d X) where
  p : X
  K : Set X
  compact : IsCompact K
  source : K ⊆ (chartAt (Vec d) p).source

structure Grid (B : Body d X) where
  tiles : Finset (Tile B)
  covers : ∀ y ∈ B.D, ∃ A ∈ tiles, A.K ∈ 𝓝 y

theorem grid_exists [T2Space X] (hB : Admissible B) : Nonempty (Grid B) := by
  classical
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have hu : B.D ⊆ ⋃ A : Tile B, interior A.K := by
    intro x _
    obtain ⟨K,hc,hi,hs⟩ := exists_compact_subset (chartAt (Vec d) x).open_source
      (mem_chart_source (Vec d) x)
    exact mem_iUnion.mpr ⟨⟨x,K,hc,hs⟩,hi⟩
  obtain ⟨T,hT⟩ := hB.2.1.elim_finite_subcover (fun A : Tile B ↦ interior A.K)
    (fun _ ↦ isOpen_interior) hu
  refine ⟨T,fun y hy ↦ ?_⟩
  obtain ⟨A,ha,h⟩ := mem_iUnion₂.mp (hT hy)
  exact ⟨A,ha,mem_interior_iff_mem_nhds.mp h⟩

namespace Tile
variable (A : Tile B)

def states (S : Set (ℝ × X)) := S ∩ Prod.snd ⁻¹' A.K
def index (S : Set (ℝ × X)) := A.states S ×ˢ sphere (0:Vec d) 1

theorem index_compact [T2Space X] (hs : IsCompact S) : IsCompact (A.index S) :=
  (hs.inter_right (A.compact.isClosed.preimage continuous_snd)).prod (isCompact_sphere _ _)

def directV (a : (ℝ × X) × Vec d) := toUnit B A.p (chartAt (Vec d) A.p a.1.2) a.2

def point (g : X → X × ℝ) (t : ℝ) (a : (ℝ × X) × Vec d) :=
  step B A.p g a.1 (A.directV a) t

def triple (g : X → X × ℝ) (t : ℝ) (a : (ℝ × X) × Vec d) :=
  (a.1,A.point g t a,A.point g (-t) a)

end Tile

namespace Grid
variable (P : Grid B)
def moves (g : X → X × ℝ) (S : Set (ℝ × X)) (t : ℝ) :=
  ⋃ A ∈ P.tiles, A.triple g t '' A.index S

theorem walks {A : Tile B} (ha : A ∈ P.tiles) (hr : A.K ∈ 𝓝 r.2)
    (g : X → X × ℝ) (S : Set (ℝ × X)) : Walks B A.p g S (P.moves g S) r := by
  filter_upwards [continuousAt_fst.snd.eventually hr] with a ha'
  intro h v hv
  obtain ⟨w,hw,rfl⟩ := toUnit_surj hv
  exact mem_iUnion₂.mpr ⟨A,ha,(a.1,w),⟨⟨h,ha'⟩,hw⟩,rfl⟩

variable [IsManifold (Iₑ d) ∞ X]
theorem small (hB : Admissible B) (hg : Agrees B g) (hs : ∀ y ∈ S, y.2 ∈ B.D) :
    Game.SmallMoves S (P.moves g S) := by
  intro r hr K hK
  obtain ⟨A,ha,ha'⟩ := P.covers _ (hs r hr)
  exact (P.walks ha ha' g S).small hB hg (A.source (mem_of_mem_nhds ha')) (hs _ hr) hK

end Grid

end Rays

end RobustWave
