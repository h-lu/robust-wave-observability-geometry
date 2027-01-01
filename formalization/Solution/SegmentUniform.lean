module

public import Solution.SegmentTests

/-! Reduce all small-step assertions to one limiting trial in one tile. -/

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


abbrev Sample (d : ℕ) (X : Type*) := (ℝ × X) × Vec d
abbrev Spot (d : ℕ) (X : Type*) := (ℝ × ℝ) × Sample d X × ℝ × X

def Exhaust (P : Grid B) (b : ℝ) (I : Set ℝ) (h : ℝ)
    (U : Tile B → Spot d X → Prop) :=
  ∀ H ∈ P.tiles, ∀ a ∈ H.index (slab B b), ∀ y ∈ I ×ˢ B.D, ∀ t ∈ J h, U H ((h,t),a,y)

variable [T2Space X] (hB : Admissible B)
include hB
theorem exhaust {U : Tile B → Spot d X → Prop} (hI : IsCompact I)
    (hU : ∀ H ∈ P.tiles, ∀ a ∈ H.index (slab B b), ∀ y ∈ I ×ˢ B.D,
      ∀ᶠ z : Spot d X in 𝓝 ((0,0),a,y), z.2.2.1 ∈ I → U H z) :
    ∀ᶠ h in 𝓝 (0:ℝ), Exhaust P b I h U := by
  apply P.tiles.finite_toSet.eventually_all.mpr
  intro H hH
  have hc : IsCompact (slab B b) := isCompact_Icc.prod hB.2.1
  have hf := (H.index_compact hc).prod (hI.prod hB.2.1)
  have ht : ∀ᶠ j in 𝓝 ((0:ℝ),(0:ℝ)), ∀ a ∈ H.index (slab B b) ×ˢ (I ×ˢ B.D),
      a.2.1 ∈ I → U H (j,a) :=
    hf.eventually_forall_of_forall_eventually
      (fun a ha ↦ hU H hH a.1 ha.1 a.2 ha.2)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp ht
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with h hh
  intro a ha y hy t ht'
  refine hd (y:=(h,t)) ?_ (a,y) ⟨ha,hy⟩ hy.1
  rw [Prod.dist_eq]
  refine max_lt hh ?_
  rw [Real.dist_eq,sub_zero]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
  exact (abs_le.mpr ht').trans_lt ((le_abs_self h).trans_lt hh)

end Rays

end RobustWave
