module

public import Solution.SegmentUniform

/-! Continuity, including the unprojected input slightly outside the physical wall. -/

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

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}


namespace Tile

def input (H : Tile B) (a : Spot d X) :=
  (decode H.p (H.raw a.2.1 a.1.2),a.2.2)

def valueAt (H : Tile B) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (a : Spot d X) :=
  H.trial Φ a.1.1 a.2.1 a.1.2 a.2.2

theorem value_zero (ha : α ∈ H₀.index S) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (y : ℝ × X) :
    H₀.valueAt Φ ((0,0),α,y) = -Φ (α.1,y) := by
  rw [valueAt,trial_zero ha]
  simp

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem raw_cont (hx : a₀.2.1.1.2 ∈ (chartAt (Vec d) H₀.p).source) (hn : a₀.2.1.2 ≠ 0) :
    ContinuousAt (fun a : Spot d X ↦ H₀.raw a.2.1 a.1.2) a₀ := by
  have ht := ((coord_regular (z:=a₀.2.1.1) hx).continuousAt.tendsto.comp
    (continuousAt_snd (p:=a₀)).fst.fst.tendsto)
  exact arc_cont hB (j₀:=fun a : Spot d X ↦ coord H₀.p a.2.1.1) ht
    ((chartAt _ H₀.p).map_source hx)
    ((direct_cont (a₀:=a₀.2.1) (A:=H₀) hB hx hn).tendsto.comp continuousAt_snd.fst.tendsto)
    continuousAt_fst.snd

theorem input_reg (ha : α ∈ H₀.index S) (y : ℝ × X) :
    ∀ᶠ a : Spot d X in 𝓝 ((0,0),α,y), ContinuousAt H₀.input a := by
  let c := chartAt (Vec d) H₀.p
  have hx := H₀.source ha.1.2
  have hn := index_ne ha
  have ht : (H₀.raw α 0).2 ∈ c.target := by rw [raw,arc_zero]; exact c.map_source hx
  have hc := raw_cont (a₀:=((0,0),α,y)) (H₀:=H₀) hB hx hn
  filter_upwards [hc.eventually (target_near ht),
    continuousAt_snd.fst.fst.snd.eventually (c.open_source.eventually_mem hx),
    continuousAt_snd.fst.snd.eventually (isOpen_ne.mem_nhds hn)] with a ht' hx' hn'
  exact (((decode_regular ht').continuousAt).tendsto.comp
    (raw_cont (a₀:=a) (H₀:=H₀) hB hx' hn').tendsto).prodMk_nhds continuousAt_snd.snd

theorem input_limit (ha : α ∈ H₀.index S) (y : ℝ × X) :
    Tendsto H₀.input (𝓝 ((0,0),α,y)) (𝓝 (α.1,y)) := by
  have hh := (input_reg hB ha y).self_of_nhds.tendsto
  rwa [show H₀.input ((0,0),α,y) = (α.1,y) by rw [input,raw_zero ha]] at hh
end Tile

end Rays

end RobustWave
