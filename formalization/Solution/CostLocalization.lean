module

public import Solution.ContactRule

/-! Sublevels of the regularized length localize uniformly in space and jointly with the time bound. -/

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

variable {D O : Set X}

theorem DistanceCost.localized (h : DistanceCost B L₀)
    (hD : IsCompact D) (hd : D ⊆ B.D) (hc : IsCompact B.D) (ho : D ⊆ interior O) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ z ∈ D ×ˢ B.D, L₀ z ≤ η^2/2 → O ∈ 𝓝 z.2 := by
  apply uniform (hD.prod hc)
  intro μ hμ f z hz _ hf
  by_cases he : L₀ z = 0
  · have ht : z.2 ∈ interior O := h.separate z he ▸ ho hz.1
    filter_upwards [hf.snd_nhds.eventually (isOpen_interior.eventually_mem ht)] with η hη
    exact fun _ ↦ mem_interior_iff_mem_nhds.mp hη
  have h₀ : Tendsto (fun η : ℝ ↦ η) μ (𝓝 0) := tendsto_id.mono_left (hμ.trans nhdsWithin_le_nhds)
  have ht : Tendsto (fun η ↦ η^2/2) μ (𝓝 (0:ℝ)) := by simpa using (h₀.pow 2).div_const 2
  filter_upwards [ht.eventually_lt ((h.cont z ⟨hd hz.1,hz.2⟩).tendsto.comp hf)
    ((h.nonneg _).lt_of_ne (Ne.symm he))] with η hη
  exact fun hn ↦ (hη.not_ge hn).elim

theorem DistanceCost.tube (h : DistanceCost B L₀)
    (hF : IsCompact F) (hd : ∀ r ∈ F, r.2 ∈ B.D) (hc : IsCompact B.D)
    (ho : F ⊆ interior R) (a : ℝ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i ∈ F ×ˢ slab B a, L₀ (positions i) ≤ η^2/2 →
      |i.1.1 - i.2.1| ≤ η → R ∈ 𝓝 i.2 := by
  apply uniform (hF.prod (isCompact_Icc.prod hc))
  intro μ hμ f i hi _ hf
  have h₀ : Tendsto (fun η : ℝ ↦ η) μ (𝓝 0) := tendsto_id.mono_left (hμ.trans nhdsWithin_le_nhds)
  by_cases he : L₀ (positions i) = 0
  · by_cases ha : i.1.1=i.2.1
    · have hx : i.1=i.2 := Prod.ext ha (h.separate _ he)
      have ht : i.2 ∈ interior R := hx ▸ ho hi.1
      filter_upwards [hf.snd_nhds.eventually (isOpen_interior.eventually_mem ht)] with η hη
      exact fun _ _ ↦ mem_interior_iff_mem_nhds.mp hη
    filter_upwards [h₀.eventually_lt (hf.fst_nhds.fst_nhds.sub hf.snd_nhds.fst_nhds).abs
      (abs_pos.mpr (sub_ne_zero.mpr ha))] with η hη
    exact fun _ hn ↦ (hη.not_ge hn).elim
  have ht : Tendsto (fun η ↦ η^2/2) μ (𝓝 (0:ℝ)) := by simpa using (h₀.pow 2).div_const 2
  have hl := (h.cont (positions i) ⟨hd _ hi.1,hi.2.2⟩).tendsto.comp
    (positions_cont.continuousAt.tendsto.comp hf)
  filter_upwards [ht.eventually_lt hl ((h.nonneg _).lt_of_ne (Ne.symm he))] with η hη
  exact fun hn ↦ (hη.not_ge hn).elim

end Rays

end RobustWave
