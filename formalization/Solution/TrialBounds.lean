module

public import Solution.TrialContinuity

/-! Uniform localization and time clearance for all nonnegative trial values. -/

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


def BoundTrial (H : Tile B) (b : ℝ) (S R : Set (ℝ × X))
    (Φ : (ℝ × X) × (ℝ × X) → ℝ) (a : Spot d X) :=
  ContinuousAt (H.valueAt Φ) a ∧ (0 ≤ H.valueAt Φ a →
    (H.input a).1.1 ∈ Ioo (-b) b ∧ (a.2.1.1 ∈ S → a.2.2 ∈ R))

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Guide.trial_reg (hh : Guide P b I S R r y₀ up Φ)
    (ha : α ∈ H₀.index (slab B b)) (hy : y₁ ∈ I ×ˢ B.D) :
    ∀ᶠ a : Spot d X in 𝓝 ((0,0),α,y₁), a.2.2.1 ∈ I → ContinuousAt (H₀.valueAt Φ) a := by
  have he := (Tile.input_limit hB ha y₁).eventually (hh.regular _ ⟨ha.1.1,hy⟩)
  filter_upwards [he,Tile.input_reg hB ha y₁] with a hh' hc
  exact fun hi ↦ (gain_cont.continuousAt.comp continuousAt_fst).sub ((hh' hi).comp hc)

theorem Guide.trial_limit (hh : Guide P b I S R r y₀ up Φ)
    (ha : α ∈ H₀.index (slab B b)) (hy : y₁ ∈ I ×ˢ B.D) :
    Tendsto (H₀.valueAt Φ) (𝓝 ((0,0),α,y₁)) (𝓝 (-Φ (α.1,y₁))) := by
  rw [←Tile.value_zero ha]
  exact (hh.trial_reg hB ha hy).self_of_nhds hy.1

theorem Guide.bounds [T2Space X] (hh : Guide P b I S R r y₀ up Φ)
    (hI : IsCompact I) (hS : IsClosed S) :
    ∀ᶠ h in 𝓝 (0:ℝ), Exhaust P b I h (fun H ↦ BoundTrial H b S R Φ) := by
  apply exhaust hB hI
  intro H _ α ha y hy
  have hc := hh.trial_reg hB ha hy
  have hi : (α.1,y) ∈ domainPair B b I := ⟨ha.1.1,hy⟩
  by_cases hp : Φ (α.1,y) ≤ 0
  · have ht := (Tile.input_limit hB ha y).fst_nhds.fst_nhds.eventually
      (isOpen_Ioo.eventually_mem (hh.inside _ hi hp))
    have hs : ∀ᶠ a : Spot d X in 𝓝 ((0,0),α,y), a.2.1.1 ∈ S → a.2.2 ∈ R := by
      by_cases hm : α.1 ∈ S
      · filter_upwards [continuousAt_snd.snd.eventually (hh.locate _ hi hm hp)] with a ha'
        exact fun _ ↦ ha'
      filter_upwards [continuousAt_snd.fst.fst.eventually (hS.isOpen_compl.eventually_mem hm)]
        with a ha'
      exact fun he ↦ (ha' he).elim
    filter_upwards [hc,ht,hs] with a h₁ h₂ h₃
    exact fun hm ↦ ⟨h₁ hm,fun _ ↦ ⟨h₂,h₃⟩⟩
  filter_upwards [hc,(hh.trial_limit hB ha hy).eventually
    (gt_mem_nhds (neg_neg_of_pos (lt_of_not_ge hp)))] with a ha' hh'
  exact fun hm ↦ ⟨ha' hm,fun hpos ↦ (not_lt.mpr hpos hh').elim⟩

end Rays

end RobustWave
