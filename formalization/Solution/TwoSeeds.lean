module

public import Solution.EnvelopeSeed

/-! Compact supports with strict local tests for every retained middle point of a witness. -/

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


variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem moving_seed (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F) (hr : (0,r₀) ∈ F)
    (hR : IsOpen R) (hf : F ⊆ R) :
    ∃ a > b, ∃ K, Seed B (J a) R (0,r₀) False K := by
  obtain ⟨P⟩ := grid_exists hB
  obtain ⟨g,hg⟩ := collar_exists hB
  obtain ⟨a,ha,S,hS,hs,hSR,hp⟩ := survival hB hw P hg hb hF hr hR hf
  have hd : r₀ ∈ B.D := (hF.hidden hr).2
  obtain ⟨a',ha',Φ,hh⟩ := close_guide hB hw P (hb.trans ha) hd hS
    (fun _ hi ↦ (hs hi).2) (hSR.trans (show R ⊆ interior R by rw [hR.interior_eq]))
  have hn : ((0:ℝ),r₀) ∉ ends X a := fun h ↦ h ⟨by dsimp; linarith,by dsimp; linarith⟩
  exact ⟨a',ha.trans ha',hh.seed hB hg isCompact_Icc hS hn
    ⟨⟨by linarith,by linarith⟩,hd⟩ hp⟩

theorem stationary_seed (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F)
    (hr : (0,r₀) ∈ F) (hD : IsOpen D) (hf : Prod.snd '' F ⊆ D) :
    ∃ a > (0:ℝ), ∃ K, Seed B (Icc (-a) (b+a)) (Prod.snd ⁻¹' D) (-a,r₀) True K := by
  obtain ⟨P⟩ := grid_exists hB
  obtain ⟨g,hg⟩ := collar_exists hB
  obtain ⟨a,ha,S,hS,hs,hSR,hp⟩ := survival hB hw P hg hb hF hr
    (hD.preimage continuous_snd) (image_subset_iff.mp hf)
  have hd : r₀ ∈ B.D := (hF.hidden hr).2
  obtain ⟨a',ha',Φ,hh⟩ := rising_guide hB hw P hb ha hd hS (fun _ hi ↦ (hs hi).2)
    ((image_subset_iff.mpr hSR).trans (show D ⊆ interior D by rw [hD.interior_eq]))
  have hn : ((0:ℝ),r₀) ∉ ends X a := fun h ↦ h ⟨by dsimp; linarith,by dsimp; linarith⟩
  exact ⟨a',ha',hh.seed hB hg isCompact_Icc hS hn
    ⟨⟨le_rfl,by linarith⟩,hd⟩ hp⟩

end Rays

end RobustWave
