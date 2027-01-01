module

public import Solution.StableCharge

/-! A single choice of small step validates the paired test at all potentially active trials. -/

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


namespace Tile

def frameAt (H : Tile B) (a : Spot d X) := coordPair (d:=d) H.p (a.2.1.1,a.2.2)
def pointAt (H : Tile B) (a : Spot d X) := (H.raw a.2.1 a.1.2,coord (d:=d) H.p a.2.2)
def localCost (H : Tile B) (Φ : (ℝ × X) × (ℝ × X) → ℝ) := Φ ∘ decodePair (d:=d) H.p
def supportsTest (H : Tile B) (up : Prop) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (a : Spot d X) :=
  a.2.2.2 ∈ (chartAt (Vec d) H.p).source ∧ SmAt (H.localCost Φ) (H.pointAt a) ∧
    CanCharge B H.p up (H.frameAt a) (H.directV a.2.1) a.1.1 a.1.2
      (fderiv ℝ (H.localCost Φ) (H.pointAt a)) (fderiv ℝ (fderiv ℝ (H.localCost Φ)) (H.pointAt a))

end Tile

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Guide.supports [T2Space X] (hh : Guide P b I S R r y₀ up Φ)
    (hI : IsCompact I) :
    ∀ᶠ h in 𝓝 (0:ℝ), Exhaust P b I h (fun H a ↦ H.valueAt Φ a = 0 → H.supportsTest up Φ a) := by
  apply exhaust hB hI
  intro H hH α ha y hy
  by_cases hp : Φ (α.1,y) = 0
  · obtain ⟨hk,hc,hr⟩ := hh.contact H hH (α.1,y) ⟨ha.1.1,hy⟩ (Or.inl ha.1.2) hp
    let z : Spot d X := ((0,0),α,y)
    have hx := H.source ha.1.2
    have hn := Tile.index_ne ha
    have he : H.pointAt z = H.frameAt z := by simp [Tile.pointAt,Tile.frameAt,Tile.raw,z,coordPair]
    have hf : ContinuousAt H.frameAt z :=
      (coordPair_cont (i:=(α.1,y)) hx hk.right).tendsto.comp
        (continuousAt_snd.fst.fst.prodMk_nhds continuousAt_snd.snd)
    have hv : ContinuousAt (fun a : Spot d X ↦ H.directV a.2.1) z :=
      (Tile.direct_cont (a₀:=α) (A:=H) hB hx hn).tendsto.comp continuousAt_snd.fst.tendsto
    have hT : ContinuousAt H.pointAt z := (Tile.raw_cont (a₀:=z) (H₀:=H) hB hx hn).prodMk_nhds hf.snd
    have hl : Tendsto H.pointAt (𝓝 z) (𝓝 (H.frameAt z)) := by
      simpa only [he] using hT.tendsto
    have h₁ : SmAt (H.localCost Φ) (H.pointAt z) := he.symm ▸ hk.smooth
    have h₂ := h₁.fderiv_right (m:=∞) (by simp)
    have h₃ := h₂.fderiv_right (m:=∞) (by simp)
    have hj : Pass B H.p (H.frameAt z) (fderiv ℝ (H.localCost Φ) (H.pointAt z))
        (fderiv ℝ (fderiv ℝ (H.localCost Φ)) (H.pointAt z)) := by rw [he]; exact hk.passes.2
    have hr' : up → dstCov (fderiv ℝ (H.localCost Φ) (H.pointAt z)) (1,0) < 0 := by
      rw [he]; exact hr
    have HD := Pass.canCharge (π₀:=fderiv ℝ (H.localCost Φ) ∘ H.pointAt)
      (π₁:=fderiv ℝ (fderiv ℝ (H.localCost Φ)) ∘ H.pointAt)
      (i₀:=z) hB hj hr' hf hv (toUnit_unit B hk.passes.2.x hn)
      continuousAt_fst.fst continuousAt_fst.snd rfl rfl
      (h₂.continuousAt.comp hT) (h₃.continuousAt.comp hT)
    filter_upwards [HD,hl.eventually hc,continuousAt_snd.snd.snd.eventually
      ((chartAt (Vec d) H.p).open_source.eventually_mem hk.right)] with a hh' hm hs
    exact fun hi _ ↦ ⟨hs,hm hi,hh'⟩
  have hn : -Φ (α.1,y) ≠ 0 := neg_ne_zero.mpr hp
  filter_upwards [(hh.trial_limit hB ha hy).eventually (isOpen_ne.mem_nhds hn)] with z hz
  exact fun _ he ↦ (hz he).elim

end Rays

end RobustWave
