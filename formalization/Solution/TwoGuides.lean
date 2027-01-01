module

public import Solution.GuideExists

/-! The two global comparisons for arbitrary weakly convex bodies and finite grids. -/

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


variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem close_guide (hw : WeakWall B) (P : Grid B) (hb : 0 < b) (hr : r₀ ∈ B.D)
    (hS : IsCompact S) (hs : ∀ r ∈ S, r.2 ∈ B.D) (hR : S ⊆ interior R) :
    ∃ a > b, ∃ Φ, Guide P b (J a) S R (0,r₀) (0,r₀) False Φ := by
  obtain ⟨L,hL⟩ := distance_exists hB
  obtain ⟨m,hm⟩ := higher_exists hB
  obtain ⟨η,h,hl,hη⟩ := ((hL.handles hB hw P).and
    ((hL.tube hS hs hB.2.1 hR (b+1)).and self_mem_nhdsWithin)).exists
  obtain ⟨a,ha,τ,hτ⟩ := close_time (2*η⁻¹) hb hη
  let a' := min a (b+1)
  have h₁ : J a' ⊆ J a := Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have h₂ : J a' ⊆ J (b+1) := Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  refine ⟨a',lt_min ha (by linarith),h.guide hB hL hm isCompact_Icc
    (fun s hs' ↦ hτ.fits s (h₁ hs')) hr hτ.middle ?_ (fun hfalse ↦ hfalse.elim)⟩
  intro i hi hs' hh hn
  exact hl i ⟨hs',h₂ hi.2.1,hi.2.2⟩ hh (hτ.localize _ (h₁ hi.2.1) _ hn).le

theorem rising_guide (hw : WeakWall B) (P : Grid B) (ht : 0 < t) (hb : t < b) (hr : r₀ ∈ B.D)
    (hS : IsCompact S) (hs : ∀ r ∈ S, r.2 ∈ B.D) {O : Set X} (hO : Prod.snd '' S ⊆ interior O) :
    ∃ a > (0:ℝ), ∃ Φ, Guide P b (Icc (-a) (t+a)) S (Prod.snd ⁻¹' O)
      (0,r₀) (-a,r₀) True Φ := by
  obtain ⟨L,hL⟩ := distance_exists hB
  obtain ⟨m,hm⟩ := higher_exists hB
  have hs' : Prod.snd '' S ⊆ B.D := image_subset_iff.mpr fun r ha ↦ hs r ha
  obtain ⟨η,h,hl,hη⟩ := ((hL.handles hB hw P).and
    ((hL.localized (hS.image continuous_snd) hs' hB.2.1 hO).and self_mem_nhdsWithin)).exists
  obtain ⟨a,ha,τ,hτ⟩ := increasing_time (2*η⁻¹) ht hb hη
  refine ⟨a,ha,h.guide hB hL hm isCompact_Icc hτ.fits hr hτ.middle ?_
    (fun _ ↦ hτ.increasing)⟩
  intro i hi hs₀ hh _
  exact continuousAt_snd.preimage_mem_nhds (hl (positions i)
    ⟨mem_image_of_mem _ hs₀,hi.2.2⟩ hh)

end Rays

end RobustWave
