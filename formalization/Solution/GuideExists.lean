module

public import Solution.GuideSmooth

/-! Choose the small strictly positive wall term after fixing the profile, preserving all quantifiers. -/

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


variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Handles.guide (h : Handles P C η L₀) (hL : DistanceCost B L₀)
    (hm : Higher B m) (hI : IsCompact I) (ht : ∀ s ∈ I, Fits τ (2*C) b η s)
    (hr : r₀ ∈ B.D) (ht₀ : τ (0,t₀) < 0)
    (hl : ∀ i ∈ domainPair B b I, i.1 ∈ S → L₀ (positions i) ≤ η^2/2 →
      τ (times i) ≤ 0 → R ∈ 𝓝 i.2)
    (hu : up → ∀ s ∈ I, ∀ t, τ (t,s) ≤ 0 → fderiv ℝ τ (t,s) (0,1) < 0) :
    ∃ Φ, Guide P b I S R (0,r₀) (t₀,r₀) up Φ := by
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), pairCost L₀ τ m e ((0,r₀),(t₀,r₀)) < 0 := by
    have ht' : Continuous (fun e ↦ pairCost L₀ τ m e ((0,r₀),(t₀,r₀))) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact mem_nhdsWithin_of_mem_nhds (ht'.continuousAt.eventually
      (gt_mem_nhds (show pairCost L₀ τ m 0 ((0,r₀),(t₀,r₀)) < 0 by
        simpa [pairCost,positions,times,hL.germ.zero hB hr] using ht₀)))
  obtain ⟨e,⟨hp,hreg⟩,he⟩ := ((he.and (h.rule hB hL hm hI ht)).and
    (eventually_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0))).exists
  have hb (i) (hi : i ∈ domainPair B b I) (hz : pairCost L₀ τ m e i ≤ 0) :
      L₀ (positions i) ≤ η^2/2 ∧ τ (times i) ≤ 0 := by
    have h₁ := hm.bound (le_of_lt he) (domainPair_spatial hi) hz
    have h₂ : -(η^2)/2 < τ (times i) := (ht _ hi.2.1).short _
    exact ⟨by linarith, by linarith [hL.nonneg (positions i)]⟩
  refine ⟨_,fun i hi ↦ hL.regular_pair hm.toRaises ht hi e,hp,fun i hi hz ↦
    (ht _ hi.2.1).inside _ (hb i hi hz).2,fun i hi hs hz ↦
    hl i hi hs (hb i hi hz).1 (hb i hi hz).2,?_⟩
  intro H hH i hi hreach hz
  have hh := hreg H hH i hi hreach hz
  have hu' := h H hH _ (domainPair_spatial hi) hreach (hb i hi hz.le).1
  refine ⟨⟨hh.left,hh.right,hh.smooth,hh.passes,rfl⟩,hu'.covered hB hm.toRaises ht e,?_⟩
  intro ha
  rw [hh.rate]
  exact hu ha _ hi.2.1 _ (hb i hi hz.le).2

end Rays

end RobustWave
