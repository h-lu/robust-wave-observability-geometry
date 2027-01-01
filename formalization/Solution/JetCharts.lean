module

public import Solution.JetPullback

/-! Coordinate tracks retain their original filter, scale and weight in both directions. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

open Rays
open Rays.Waves (Slot)
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [TopologicalSpace Y] [ChartedSpace (Vec n) Y]
    {p : X} {q : Y} {z : ℝ × X} {r : ℝ × Y} {f : ℝ × Y → ℝ} {g : ℝ × X → ℝ}
    {φ : ℝ × X → ℝ × Y}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W} {S : Track n Y W}
    {F : Family ι X} {G : Family ι Y} {m : ℕ} {e : ℤ} {c : Bool}
variable [IsManifold (Iₑ d) ∞ X] [IsManifold (Iₑ n) ∞ Y]


omit [IsManifold (Iₑ n) ∞ Y] [IsManifold (Iₑ d) ∞ X] in
def Track.map (T : Track d X W) (φ : ℝ × X → ℝ × Y) (h : ChartMap d n φ T.limit) :
    Track n Y W :=
  ⟨φ ∘ T.atPt,φ T.limit,h.self_of_nhds.continuousAt.tendsto.comp T.tend⟩

theorem Jets.compose (h : ChartMap d n φ T.limit)
    (hg : Jets (T.map φ h) e c G) : Jets T e c (fun i ↦ G i ∘ φ) :=
  hg.pull h rfl (Eventually.of_forall fun _ ↦ rfl)

omit [IsManifold (Iₑ n) ∞ Y]

theorem coord_map (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ChartMap d d (coord (d:=d) p) z :=
  (patch hz).mono fun _ h ↦ coord_regular h

theorem decode_map {x : Site d} (hx : x.2 ∈ (chartAt (Vec d) p).target) :
    ChartMap d d (decode p) x :=
  (target_near hx).mono fun _ h ↦ decode_regular h

def Track.chart (T : Track d X W) {p : X}
    (hp : T.limit.2 ∈ (chartAt (Vec d) p).source) : Track d (Vec d) W :=
  T.map (coord p) (coord_map hp)

theorem Jets.chart (hf : Jets T e c F)
    (hp : T.limit.2 ∈ (chartAt (Vec d) p).source) :
    Jets (T.chart hp) e c (fun i ↦ localField p (F i)) := by
  apply Jets.pull (φ:=decode (d:=d) p) hf (decode_map ((chartAt _ _).map_source hp))
  · exact (decode_coord hp).symm
  · exact (T.tend.eventually (patch hp)).mono fun _ h ↦ (decode_coord h).symm

theorem Jets.from_chart {H : Family ι (Vec d)}
    {hp : T.limit.2 ∈ (chartAt (Vec d) p).source} (hf : Jets (T.chart hp) e c H) :
    Jets T e c (fun i ↦ H i ∘ coord p) :=
  Jets.compose (coord_map hp) hf

theorem Jets.unChart {hp : T.limit.2 ∈ (chartAt (Vec d) p).source}
    (hf : Jets (T.chart hp) e c (fun i ↦ localField p (F i))) : Jets T e c F := by
  apply hf.from_chart.congr
  filter_upwards [T.tend.eventually (patch hp)] with i hi
  exact (patch hi).mono fun _ h ↦ congrArg (F i) (decode_coord h)

omit [IsManifold (Iₑ d) ∞ X] in
theorem smooth_map {f : Site d → Site n} {x : Site d} (hf : Sm f) :
    ChartMap d n f x := by
  refine Eventually.of_forall fun z ↦ ?_
  simpa +instances only [←modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    contMDiffAt_iff_contDiffAt] using (hf.contDiffAt (x:=z))

end Lorentz.Repair

end RobustWave
