module

public import Solution.PatchControl

/-! Uniform choice of a curvature constant and a width for all charts of a finite grid. -/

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


def Tile.reaches (H : Tile B) (z : X × X) := z.1 ∈ H.K ∨ z.2 ∈ H.K

def Handles (P : Grid B) (C η : ℝ) (L : X × X → ℝ) : Prop :=
  ∀ H ∈ P.tiles, ∀ z ∈ B.D ×ˢ B.D, H.reaches z → L z ≤ η^2/2 → Uses B H.p C L z

variable [T2Space X]

theorem Tile.near {H : Tile B} {z : X × X} (hn : ¬ H.reaches z) :
    ∀ᶠ y in 𝓝 z, ¬ H.reaches y :=
  ((H.compact.isClosed.preimage continuous_fst).union
    (H.compact.isClosed.preimage continuous_snd)).isOpen_compl.eventually_mem hn

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem DistanceCost.handles (hw : WeakWall B) (h : DistanceCost B L₀) (P : Grid B) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), Handles P η⁻¹ η L₀ := by
  apply P.tiles.finite_toSet.eventually_all.mpr
  intro H _
  apply uniform (hB.2.1.prod hB.2.1)
  intro μ hμ f z hz _ hf
  by_cases hr : H.reaches z
  · by_cases hn : L₀ z = 0
    · obtain ⟨x,y⟩ := z
      have hy : x=y := h.separate _ hn
      subst y
      obtain ⟨C,_,he⟩ := h.germ.chords hB hw hz.1 (H.source (hr.elim id id))
      have ht := tendsto_inv_nhdsGT_zero.mono_left hμ
      filter_upwards [hf.eventually he,ht.eventually (eventually_ge_atTop C)] with η hη hC
      exact fun _ _ ↦ hη _ hC
    have ht : Tendsto (fun η : ℝ ↦ η^2/2) μ (𝓝 0) := by
      have h₀ : Tendsto (fun η : ℝ ↦ η) μ (𝓝 0) := tendsto_id.mono_left (hμ.trans nhdsWithin_le_nhds)
      simpa using (h₀.pow 2).div_const 2
    filter_upwards [ht.eventually_lt ((h.cont _ hz).tendsto.comp hf)
      ((h.nonneg _).lt_of_ne (Ne.symm hn))] with η hη
    exact fun _ hb ↦ (hη.not_ge hb).elim
  filter_upwards [hf.eventually (Tile.near hr)] with η hη
  exact fun hr' ↦ (hη hr').elim

end Rays

end RobustWave
