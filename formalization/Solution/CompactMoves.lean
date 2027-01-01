module

public import Solution.MoveTiles

/-! Compact move graphs with both successors in the physical domain, uniformly for small steps. -/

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


namespace Tile
variable {A : Tile B} {a₀ : (ℝ × X) × Vec d}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem direct_cont (hs : a₀.1.2 ∈ (chartAt (Vec d) A.p).source)
    (hn : a₀.2 ≠ 0) : ContinuousAt A.directV a₀ :=
  hB.toUnit_cont (((chartAt (Vec d) A.p).continuousAt hs).tendsto.comp continuousAt_fst.snd.tendsto)
    ((chartAt _ A.p).map_source hs) continuousAt_snd hn

theorem point_reg (hg : Agrees B g) (hs : ∀ y ∈ S, y.2 ∈ B.D) (ha : a₀ ∈ A.index S) :
    ∀ᶠ a in 𝓝 ((0:ℝ),a₀), ContinuousAt (A.point g a.1) a.2 ∧ (A.point g a.1 a.2).2 ∈ B.D := by
  have hx := A.source ha.1.2
  have hn : a₀.2 ≠ 0 := by
    intro he
    have hw := ha.2
    simp [he] at hw
  have hv := direct_cont (A:=A) hB hx hn
  have hr := step_reg hB (u₀:=((0:ℝ),a₀)) hg continuousAt_snd.fst hx (hs _ ha.1.1)
    (hv.comp continuousAt_snd) continuousAt_fst rfl
  filter_upwards [hr,continuousAt_snd.fst.snd.eventually
    ((chartAt (Vec d) A.p).open_source.eventually_mem hx),continuousAt_snd.snd.eventually
      (isOpen_ne.mem_nhds hn)] with a hh hs' hn'
  have hx' := (chartAt (Vec d) A.p).map_source hs'
  exact ⟨hh.1.tendsto.comp (arc_cont hB ((coord_regular hs').continuousAt.comp continuousAt_fst)
    hx' (direct_cont (A:=A) hB hs' hn') continuousAt_const).tendsto,hh.2⟩

variable [T2Space X]
theorem triple_reg (A : Tile B) (hg : Agrees B g)
    (hc : IsCompact S) (hs : ∀ y ∈ S, y.2 ∈ B.D) :
    ∀ᶠ h in 𝓝 (0:ℝ), IsCompact (A.triple g h '' A.index S) ∧
      ∀ z ∈ A.triple g h '' A.index S, z.2.1.2 ∈ B.D ∧ z.2.2.2 ∈ B.D := by
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ A.index S, ContinuousAt (A.point g t) a ∧
      (A.point g t a).2 ∈ B.D := (A.index_compact hc).eventually_forall_of_forall_eventually
        (fun _ ha ↦ point_reg hB hg hs ha)
  have ht' : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [ht,ht'.eventually ht] with h hp hn
  constructor
  · exact (A.index_compact hc).image_of_continuousOn (fun a ha ↦
      (continuousAt_fst.prodMk_nhds ((hp _ ha).1.prodMk_nhds (hn _ ha).1)).mono_left nhdsWithin_le_nhds)
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨(hp _ ha).2,(hn _ ha).2⟩
end Tile

theorem Grid.compact_moves [T2Space X] [IsManifold (Iₑ d) ∞ X]
    (P : Grid B) (hB : Admissible B) (hg : Agrees B g)
    (hc : IsCompact S) (hs : ∀ y ∈ S, y.2 ∈ B.D) :
    ∀ᶠ h in 𝓝 (0:ℝ), IsCompact (P.moves g S h) ∧
      ∀ z ∈ P.moves g S h, z.2.1.2 ∈ B.D ∧ z.2.2.2 ∈ B.D := by
  have hh := (P.tiles.finite_toSet.eventually_all.mpr fun A _ ↦ A.triple_reg hB hg hc hs)
  filter_upwards [hh] with h he
  constructor
  · exact P.tiles.finite_toSet.isCompact_biUnion fun A ha ↦ (he A ha).1
  intro z hz
  obtain ⟨A,ha,hz'⟩ := mem_iUnion₂.mp hz
  exact (he A ha).2 z hz'

end Rays

end RobustWave
