module

public import Solution.FinitePanels

/-! Both support geometries in spacetime. In the stationary case the minimum crosses zero at strictly negative time derivative. -/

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

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}


variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem moving_sides (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F) (hr : (0,r₀) ∈ F)
    (hR : IsOpen R) (hf : F ⊆ R) :
    ∃ a > b, ∃ A, Sides B False (J a) R (0,r₀) A := by
  obtain ⟨a,ha,K,hk⟩ := moving_seed hB hw hb hF hr hR hf
  exact ⟨a,ha,hk.panels hB hw isCompact_Icc hR⟩

theorem vertical_sides (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F)
    (hr : (0,r₀) ∈ F) (hD : IsOpen D) (hf : Prod.snd '' F ⊆ D) :
    ∃ a > (0:ℝ), ∃ A, Sides B True (Icc (-a) (b+a)) (Prod.snd ⁻¹' D) (-a,r₀) A := by
  obtain ⟨a,ha,K,hk⟩ := stationary_seed hB hw hb hF hr hD hf
  exact ⟨a,ha,hk.panels hB hw isCompact_Icc (hD.preimage continuous_snd)⟩

end Rays

end RobustWave
