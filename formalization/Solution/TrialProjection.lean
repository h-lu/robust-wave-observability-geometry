module

public import Solution.PairProjection

/-! The projection inequality holds at every zero trial for sufficiently small time steps. -/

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


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Guide.projection [T2Space X] (hh : Guide P b I S R r y₀ up Φ)
    (hI : IsCompact I) (hg : Agrees B g) :
    ∀ᶠ h in 𝓝 (0:ℝ), Exhaust P b I h (fun H a ↦ H.valueAt Φ a = 0 →
      Φ (H.point g a.1.2 a.2.1,a.2.2) ≤ Φ (H.input a)) := by
  apply exhaust hB hI
  intro H hH α ha y hy
  by_cases hp : Φ (α.1,y) = 0
  · have he := (hh.contact H hH (α.1,y) ⟨ha.1.1,hy⟩ (Or.inl ha.1.2) hp).1
    filter_upwards [(Tile.input_limit hB ha y).eventually (he.order hB hg ha.1.1.2)] with z hz
    exact fun _ _ ↦ hz
  have hn : -Φ (α.1,y) ≠ 0 := neg_ne_zero.mpr hp
  filter_upwards [(hh.trial_limit hB ha hy).eventually (isOpen_ne.mem_nhds hn)] with z hz
  exact fun _ he ↦ (hz he).elim

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem Plays.open_parameter (hp : Plays P g b h S T r)
    (hh : 0 < h) (ha : α ∈ H₀.kept g b h T) (ht : t ∈ J h)
    (hb : BoundTrial H₀ b S R Φ ((h,t),α,y₁))
    (he : H₀.trial Φ h α t y₁ = 0) (horder : Φ (H₀.point g t α,y₁) ≤ Φ (H₀.input ((h,t),α,y₁)))
    (hn : ¬ coversAt P g b h T Φ (Ioi 0) y₁) :
    t ∈ Ioo (-h) h := by
  by_contra hne
  have hw : t=-h ∨ t=h := by rcases ht with ⟨h₁,h₂⟩; rw [mem_Ioo] at hne; grind
  have hy : H₀.point g t α ∈ ends X b ∪ T := by
    rcases hw with he'|he'
    · rw [he']; exact ha.2.2
    · rw [he']; exact ha.2.1
  have hi : H₀.point g t α ∉ ends X b := fun h' ↦ h' (hb.2 he.ge).1
  apply hn
  apply hp.positive hh (hy.resolve_left hi) hi
  refine horder.trans ?_
  change gain h t - Φ (H₀.input ((h,t),α,y₁)) = 0 at he
  have hneg : gain h t ≤ 0 := by
    rcases hw with he'|he' <;> rw [gain,he'] <;> nlinarith [pow_pos hh 3]
  linarith

end Rays

end RobustWave
