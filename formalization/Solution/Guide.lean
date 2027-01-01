module

public import Solution.CostLocalization

/-! Requirements on one comparison for both the retained set and the construction of sides. -/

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


def covered (p : X) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (i : (ℝ × X) × (ℝ × X))
    (I : Set ℝ) (d : ℕ) [ChartedSpace (Vec d) X] :=
  ∀ᶠ j in 𝓝 (coordPair (d:=d) p i), j.2.1 ∈ I → SmAt (Φ ∘ decodePair p) j

structure Guide (P : Grid B) (b : ℝ) (I : Set ℝ) (S R : Set (ℝ × X))
    (r y₀ : ℝ × X) (up : Prop) (Φ : (ℝ × X) × (ℝ × X) → ℝ) : Prop where
  regular : ∀ i ∈ domainPair B b I, ∀ᶠ u in 𝓝 i, u.2.1 ∈ I → ContinuousAt Φ u
  middle : Φ (r,y₀) < 0
  inside : ∀ i ∈ domainPair B b I, Φ i ≤ 0 → i.1.1 ∈ Ioo (-b) b
  locate : ∀ i ∈ domainPair B b I, i.1 ∈ S → Φ i ≤ 0 → R ∈ 𝓝 i.2
  contact : ∀ H ∈ P.tiles, ∀ i ∈ domainPair B b I, H.reaches (positions i) → Φ i = 0 →
    GoodPair B H.p Φ i (endRate (d:=d) H.p Φ i) ∧ covered H.p Φ i I d ∧
    (up → endRate (d:=d) H.p Φ i < 0)

theorem Guide.cont (h : Guide P b I S R r y₀ up Φ) (hi : i ∈ domainPair B b I) :
    ContinuousAt Φ i :=
  (h.regular i hi).self_of_nhds hi.2.1

theorem Guide.comparison (h : Guide P b (J a₁) F R r r up Φ) (hf : F ⊆ slab B b) :
    Comparison P b a₁ F R r Φ := by
  have hd : F ×ˢ slab B a₁ ⊆ domainPair B b (J a₁) := prod_mono hf Subset.rfl
  refine ⟨fun _ hi ↦ h.cont (hd hi),fun i hi ↦ h.locate i (hd hi) hi.1,h.middle,?_⟩
  intro i hi hh
  obtain ⟨H,hH,hK⟩ := P.covers _ hi.2.2
  have hc := (h.contact H hH i (hd hi) (Or.inr (mem_of_mem_nhds hK)) hh).1
  exact ⟨h.inside i (hd hi) hh.le,H,hH,hc.left,hK,hc.passes⟩

end Rays

end RobustWave
