module

public import Solution.TwoGuides

/-! The projected two-successor construction in every neighborhood, with a strictly enlarged terminal time. -/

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


def Persists (P : Grid B) (g : X → X × ℝ) (a : ℝ) (S : Set (ℝ × X))
    (r : ℝ × X) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), Game.Supports (slab B a) S (ends X a) (P.moves g (slab B a) h) r

variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem survival (hw : WeakWall B) (P : Grid B) (hg : Agrees B g)
    (hb : 0 < b) (hF : Stays B b F) (hr : (0,r₀) ∈ F) (hR : IsOpen R) (hf : F ⊆ R) :
    ∃ a > b, ∃ S, IsCompact S ∧ S ⊆ slab B a ∧ S ⊆ R ∧ Persists P g a S (0,r₀) := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have hc := stays_compact hB hF
  obtain ⟨K,hK,hFK,hKR⟩ := exists_compact_between hc hR hf
  have hd : r₀ ∈ B.D := (hF.hidden hr).2
  obtain ⟨a,ha,Φ,hh⟩ := close_guide hB hw P hb hd hc (fun _ hi ↦ (hF.hidden hi).2) hFK
  have ha' : (0,r₀) ∈ slab B a := ⟨⟨by linarith,by linarith⟩,hd⟩
  have he := (hh.comparison hF.hidden).survive hB hg hF hK.isClosed hr ha'
  refine ⟨a,ha,slab B a ∩ K,(isCompact_Icc.prod hB.2.1).inter_right hK.isClosed,
    inter_subset_left,inter_subset_right.trans hKR,?_⟩
  filter_upwards [he] with h hh'
  obtain ⟨L,hL,hl,hr',hm⟩ := hh'
  exact ⟨L,hL,subset_inter (hl.trans inter_subset_left) hl,hr',hm⟩

end Rays

end RobustWave
