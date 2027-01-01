module

public import Solution.CompactMoves

/-! Survival for an admissible comparison on a closed physical slab with two-sided projected moves. -/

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


def slab (B : Body d X) (a : ℝ) := J a ×ˢ B.D
def ends (X : Type*) (a : ℝ) := {y : ℝ × X | y.1 ∉ Ioo (-a) a}

theorem ends_closed (X : Type*) [TopologicalSpace X] (a : ℝ) : IsClosed (ends X a) :=
  (isOpen_Ioo.preimage continuous_fst).isClosed_compl

theorem slab_or_ends {a : ℝ} (h : r.2 ∈ B.D) : r ∈ slab B a ∪ ends X a := by
  by_cases hr : r.1 ∈ Ioo (-a) a
  · exact Or.inl ⟨Ioo_subset_Icc_self hr,h⟩
  exact Or.inr hr

def Passes (B : Body d X) (p : X) (Φ : (ℝ × X) × (ℝ × X) → ℝ)
    (i : (ℝ × X) × (ℝ × X)) :=
  let j := coordPair (d:=d) p i
  let φ := Φ ∘ decodePair (d:=d) p
  ContDiffAt ℝ 2 φ j ∧ Pass B p j (fderiv ℝ φ j) (fderiv ℝ (fderiv ℝ φ) j)

structure Comparison (P : Grid B) (b a : ℝ) (F R : Set (ℝ × X))
    (r : ℝ × X) (Φ : (ℝ × X) × (ℝ × X) → ℝ) : Prop where
  cont : ∀ i ∈ F ×ˢ slab B a, ContinuousAt Φ i
  locate : ∀ i ∈ F ×ˢ slab B a, Φ i ≤ 0 → R ∈ 𝓝 i.2
  initial : Φ (r,r) < 0
  contact : ∀ i ∈ F ×ˢ slab B a, Φ i = 0 → i.1.1 ∈ Ioo (-b) b ∧
    ∃ A ∈ P.tiles, i.1.2 ∈ (chartAt (Vec d) A.p).source ∧ A.K ∈ 𝓝 i.2.2 ∧ Passes B A.p Φ i

theorem stays_compact (hB : Admissible B) (hF : Stays B b F) : IsCompact F :=
  (isCompact_Icc.prod hB.2.1).of_isClosed_subset hF.closed hF.hidden

variable [T2Space X] [IsManifold (Iₑ d) ∞ X] {P : Grid B} {a₁ : ℝ}

theorem Comparison.survive (h : Comparison P b a₁ F R r Φ) (hB : Admissible B)
    (hg : Agrees B g) (hF : Stays B b F) (hR : IsClosed R) (hr : r ∈ F) (ha : r ∈ slab B a₁) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Game.Supports (slab B a₁) R (ends X a₁) (P.moves g (slab B a₁) t) r := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have hc : IsCompact (slab B a₁) := isCompact_Icc.prod hB.2.1
  have hs : ∀ y ∈ slab B a₁, y.2 ∈ B.D := fun _ hy ↦ hy.2
  refine Game.supports_eventually (stays_compact hB hF) hc hR (ends_closed _ _)
    (P.small hB hg hs) ?_ h.cont h.locate hr ha h.initial ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (P.compact_moves hB hg hc hs)] with t ht
    exact ⟨ht.1,fun z hz ↦ ⟨slab_or_ends (ht.2 z hz).1,slab_or_ends (ht.2 z hz).2⟩⟩
  rintro L hl hL hc' ⟨hm,i,hi,he⟩
  have hi' : i ∈ F ×ˢ slab B a₁ := ⟨hi.1,hl hi.2⟩
  obtain ⟨ht,A,hA,hx,hy,hp⟩ := h.contact i hi' he
  exact no_first_touch hB hg hF hs hl hL hc' hi ht (h.locate i hi' he.le) hx
    (A.source (mem_of_mem_nhds hy)) (P.walks hA hy g _) hm he .rfl hp.1 hp.2

end Rays

end RobustWave
