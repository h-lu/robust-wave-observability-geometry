module

public import Solution.SupportTest

/-! Closed nonnegative and relatively open positive trial sets. -/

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


def high (P : Grid B) (g : X → X × ℝ) (b h : ℝ) (I : Set ℝ) (T : Set (ℝ × X))
    (Φ : (ℝ × X) × (ℝ × X) → ℝ) :=
  {y ∈ I ×ˢ B.D | coversAt P g b h T Φ (Ici 0) y}

def Tile.choices (H : Tile B) (g : X → X × ℝ) (b h : ℝ) (I : Set ℝ) (T : Set (ℝ × X))
    (Φ : (ℝ × X) × (ℝ × X) → ℝ) : Set (Spot d X) :=
  (({h} ×ˢ J h) ×ˢ (H.kept g b h T ×ˢ (I ×ˢ B.D))) ∩ H.valueAt Φ ⁻¹' Ici 0

theorem Plays.index (hp : Plays P g b h S T r) (ha : α ∈ H₀.kept g b h T) :
    α ∈ H₀.index (slab B b) := ⟨⟨(hp.sub ha.1.1.1).1,ha.1.1.2⟩,ha.1.2⟩

theorem Plays.closed_trials (hp : Plays P g b h S T r)
    (hc : IsCompact B.D) (hI : IsCompact I)
    (hk : ∀ H ∈ P.tiles, IsCompact (H.kept g b h T))
    (hb : Exhaust P b I h (fun H ↦ BoundTrial H b S R Φ)) :
    IsCompact (high P g b h I T Φ) := by
  let A := fun H : Tile B ↦ H.choices g b h I T Φ
  have he : high P g b h I T Φ =
      (fun a : Spot d X ↦ a.2.2) '' (⋃ H ∈ P.tiles, A H) := by
    ext y
    constructor
    · rintro ⟨hy,H,hH,a,ha,t,ht,he⟩
      exact ⟨((h,t),a,y),mem_iUnion₂.mpr ⟨H,hH,⟨⟨⟨rfl,ht⟩,ha,hy⟩,he⟩⟩,rfl⟩
    rintro ⟨⟨⟨u,t⟩,a,y⟩,ha,rfl⟩
    obtain ⟨H,hH,⟨⟨⟨hu,ht⟩,ha',hy⟩,he⟩⟩ := mem_iUnion₂.mp ha
    change u=h at hu
    subst u
    exact ⟨hy,H,hH,a,ha',t,ht,he⟩
  rw [he]
  apply IsCompact.image _ continuous_snd.snd
  apply P.tiles.finite_toSet.isCompact_biUnion
  intro H hH
  apply compact_part ((isCompact_singleton.prod isCompact_Icc).prod
    ((hk H hH).prod (hI.prod hc))) isClosed_Ici
  rintro ⟨⟨u,t⟩,a,y⟩ ⟨⟨hu,ht⟩,ha,hy⟩
  change u=h at hu
  subst u
  exact (hb H hH a (hp.index ha) y hy t ht).1.continuousWithinAt

theorem Plays.positive_near (hp : Plays P g b h S T r)
    (hb : Exhaust P b I h (fun H ↦ BoundTrial H b S R Φ))
    (hy : y₁ ∈ I ×ˢ B.D) (he : coversAt P g b h T Φ (Ioi 0) y₁) :
    ∀ᶠ y in 𝓝 y₁, coversAt P g b h T Φ (Ioi 0) y := by
  obtain ⟨H,hH,a,ha,t,ht,he'⟩ := he
  have hc : ContinuousAt (H.trial Φ h a t) y₁ :=
    (hb H hH a (hp.index ha) y₁ hy t ht).1.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id))
  filter_upwards [hc.eventually (lt_mem_nhds he')] with y he
  exact ⟨H,hH,a,ha,t,ht,he⟩

end Rays

end RobustWave
