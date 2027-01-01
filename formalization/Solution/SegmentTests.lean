module

public import Solution.KeptSegments

/-! Rules for actual active and inactive trials of a surviving set. -/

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


def coversAt (P : Grid B) (g : X → X × ℝ) (b h : ℝ) (T : Set (ℝ × X))
    (Φ : (ℝ × X) × (ℝ × X) → ℝ) (U : Set ℝ) (y : ℝ × X) :=
  ∃ H ∈ P.tiles, ∃ a ∈ H.kept g b h T, ∃ t ∈ J h, H.trial Φ h a t y ∈ U

structure Plays (P : Grid B) (g : X → X × ℝ) (b h : ℝ) (S T : Set (ℝ × X))
    (r : ℝ × X) : Prop where
  compact : IsCompact T
  sub : T ⊆ slab B b ∩ S
  middle : r ∈ T
  next : ∀ x ∈ T, x ∉ ends X b → ∃ H ∈ P.tiles, ∃ a ∈ H.kept g b h T, a.1=x

theorem Persists.plays (hh : Persists P g b S r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ T, Plays P g b h S T r := by
  filter_upwards [hh] with h hn
  obtain ⟨T,hc,hs,hr,hb⟩ := hn
  refine ⟨T,hc,hs,hr,?_⟩
  intro x hx ht
  obtain ⟨u,v,hM,hu,hv⟩ := hb x hx ht
  obtain ⟨H,hH,a,ha,he⟩ := mem_iUnion₂.mp hM
  have he₁ : a.1=x := congr_arg Prod.fst he
  have he₂ : (H.point g h a,H.point g (-h) a) = (u,v) := congr_arg Prod.snd he
  refine ⟨H,hH,a,⟨⟨⟨he₁.symm ▸ hx,ha.1.2⟩,ha.2⟩,?_⟩,he₁⟩
  change (H.point g h a,H.point g (-h) a) ∈ (ends X b ∪ T) ×ˢ (ends X b ∪ T)
  exact he₂.symm ▸ (show (u,v) ∈ (ends X b ∪ T) ×ˢ (ends X b ∪ T) from ⟨hu,hv⟩)

theorem Plays.positive (hp : Plays P g b h S T r) (hh : 0 < h)
    (hy : y₁ ∈ T) (ht : y₁ ∉ ends X b) (he : Φ (y₁,y₀) ≤ 0) :
    coversAt P g b h T Φ (Ioi 0) y₀ := by
  obtain ⟨H,hH,a,ha,rfl⟩ := hp.next _ hy ht
  refine ⟨H,hH,a,ha,0,⟨by linarith,hh.le⟩,?_⟩
  rw [H.trial_zero ha.1]
  exact sub_pos.mpr (lt_of_le_of_lt he (by positivity))

theorem short_intervals {P : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0:ℝ), P t) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ t ∈ J h, P t := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [gt_mem_nhds hδ] with h hh
  intro t ht
  exact hd (by rw [Real.dist_eq,sub_zero]; exact (abs_le.mpr ht).trans_lt hh)

end Rays

end RobustWave
