module

public import Solution.Survival

/-! Compact sets of permitted segments over the retained states. -/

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


def gain (h t : ℝ) := h * (h^2 - 2*t^2)

theorem gain_cont : Continuous (fun a : ℝ × ℝ ↦ gain a.1 a.2) :=
  continuous_fst.mul ((continuous_fst.pow 2).sub (continuous_const.mul (continuous_snd.pow 2)))

theorem compact_part {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {s : Set Y} {t : Set Z} {f : Y → Z} (hs : IsCompact s) (ht : IsClosed t)
    (hf : ContinuousOn f s) : IsCompact (s ∩ f ⁻¹' t) := by
  obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp hf t ht
  rw [inter_comm,he]
  exact hs.inter_left hu

namespace Tile

def raw (H : Tile B) (α : (ℝ × X) × Vec d) (t : ℝ) :=
  arc B H.p (coord H.p α.1) (H.directV α) t

def trial (H : Tile B) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (h : ℝ)
    (α : (ℝ × X) × Vec d) (t : ℝ) (y : ℝ × X) :=
  gain h t - Φ (decode H.p (H.raw α t),y)

def kept (H : Tile B) (g : X → X × ℝ) (b h : ℝ) (T : Set (ℝ × X)) :=
  H.index T ∩ (fun α ↦ (H.point g h α,H.point g (-h) α)) ⁻¹'
    ((ends X b ∪ T) ×ˢ (ends X b ∪ T))

theorem index_ne (ha : α ∈ H₀.index S) : α.2 ≠ 0 := by
  intro he
  have hw := ha.2
  simp [he] at hw

theorem raw_zero (ha : α ∈ H₀.index S) : decode H₀.p (H₀.raw α 0) = α.1 := by
  rw [raw,arc_zero,decode_coord (H₀.source ha.1.2)]

theorem trial_zero (ha : α ∈ H₀.index S) (Φ : (ℝ × X) × (ℝ × X) → ℝ)
    (h : ℝ) (y : ℝ × X) :
    H₀.trial Φ h α 0 y = h^3 - Φ (α.1,y) := by
  rw [trial,raw_zero ha,gain]
  ring

variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem kept_compact (H : Tile B) (hg : Agrees B g) (b : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ T ⊆ slab B b, IsCompact T → IsCompact (H.kept g b h T) := by
  have hc : IsCompact (slab B b) := isCompact_Icc.prod hB.2.1
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ H.index (slab B b), ContinuousAt (H.point g t) a ∧
      (H.point g t a).2 ∈ B.D :=
    (H.index_compact hc).eventually_forall_of_forall_eventually
      fun _ ha ↦ point_reg (S:=slab B b) hB hg (fun _ hs ↦ hs.2) ha
  have hn : Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [ht,hn.eventually ht] with h hp hm
  intro T hs hT
  have he := (ends_closed X b).union hT.isClosed
  apply compact_part (H.index_compact hT) (he.prod he)
  intro a ha
  have ha' : a ∈ H.index (slab B b) := ⟨⟨hs ha.1.1,ha.1.2⟩,ha.2⟩
  exact ((hp _ ha').1.prodMk_nhds (hm _ ha').1).mono_left nhdsWithin_le_nhds

end Tile

end Rays

end RobustWave
