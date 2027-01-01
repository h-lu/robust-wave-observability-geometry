module

public import Solution.LengthPatch

/-! A global continuous nonnegative cost agreeing with the local action germ at the physical diagonal. -/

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


structure DistanceCost (B : Body d X) (L : X × X → ℝ) : Prop where
  germ : LengthGerm B L
  regular : ∀ z ∈ B.D ×ˢ B.D, ∀ᶠ y in 𝓝 z, ContinuousAt L y
  nonneg : ∀ z, 0 ≤ L z
  separate : ∀ z, L z = 0 → z.1=z.2

theorem DistanceCost.cont (h : DistanceCost B L₀) (z) (hz : z ∈ B.D ×ˢ B.D) : ContinuousAt L₀ z :=
  (h.regular z hz).self_of_nhds

variable [T2Space X] [IsManifold (Iₑ d) ∞ X]

theorem distance_exists (hB : Admissible B) : ∃ L, DistanceCost B L := by
  classical
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  obtain ⟨L,hL⟩ := length_exists hB
  let D := (fun x : X ↦ (x,x)) '' B.D
  have hd : IsCompact D := hB.2.1.image (continuous_id.prodMk continuous_id)
  have hu : D ⊆ interior {z | sound L z} := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hL.near hB hx)
  obtain ⟨K,hK,hDK,hKu⟩ := exists_compact_between hd isOpen_interior hu
  have hh : ∀ z ∈ K, sound L z := fun _ hz ↦ interior_subset (hKu hz)
  let boundary := (K \ interior K) ∩ (B.D ×ˢ B.D)
  have hb : IsCompact boundary :=
    (hK.diff isOpen_interior).inter_right (hB.2.1.isClosed.prod hB.2.1.isClosed)
  have hp : ∀ z ∈ boundary, 0 < L z := by
    intro z hz
    obtain ⟨-,h₁,h₂⟩ := hh z hz.1.1
    exact h₁.lt_of_ne fun h ↦ hz.1.2 (hDK ⟨z.1,hz.2.1,Prod.ext rfl (h₂ h.symm)⟩)
  obtain ⟨l,hl,hb'⟩ := hb.exists_forall_le' (fun z hz ↦ (hh z hz.1.1).1.continuousWithinAt) hp
  let S := fun z ↦ if z ∈ K then min (L z) (l/2) else l/2
  have hg : LengthGerm B S := by
    intro x hx p y A ha
    refine EventuallyEq.trans ?_ (hL _ hx _ _ A ha)
    have h₁ := hDK (show (x,x) ∈ D from ⟨x,hx,rfl⟩)
    have h₂ : L (x,x) < l/2 := by rw [hL.zero hB hx]; exact half_pos hl
    filter_upwards [mem_interior_iff_mem_nhds.mp h₁,
      (hh _ (interior_subset h₁)).1.eventually (gt_mem_nhds h₂)] with z hz hz'
    exact (ite_eq_left hz).trans (min_eq_left (le_of_lt hz'))
  have hc (z) (hz : z ∈ B.D ×ˢ B.D) : ∀ᶠ y in 𝓝 z, ContinuousAt S y := by
    by_cases hi : z ∈ interior K
    · filter_upwards [isOpen_interior.eventually_mem hi] with y hy
      refine ContinuousAt.congr ((hh _ (interior_subset hy)).1.min
        (continuousAt_const (y:=l/2))) ?_
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact (ite_eq_left hw).symm
    have he : S =ᶠ[𝓝 z] fun _ ↦ l/2 := by
      by_cases hk : z ∈ K
      · have h₁ := (half_lt_self hl).trans_le (hb' z ⟨⟨hk,hi⟩,hz⟩)
        filter_upwards [(hh z hk).1.eventually (lt_mem_nhds h₁)] with w hw
        unfold S
        split
        · exact min_eq_right (le_of_lt hw)
        · rfl
      filter_upwards [hK.isClosed.isOpen_compl.eventually_mem hk] with w hw
      exact ite_eq_right hw
    exact he.eventuallyEq_nhds.mono fun _ hy ↦ continuousAt_const.congr hy.symm
  refine ⟨S,hg,hc,?_,?_⟩
  · intro z
    unfold S
    split
    · exact le_min (hh z ‹_›).2.1 (half_pos hl).le
    · exact (half_pos hl).le
  intro z hs
  by_cases hk : z ∈ K
  · have hh' := hh z hk
    rw [show S z = _ from ite_eq_left hk] at hs
    exact hh'.2.2 (hh'.2.1.eq_or_lt.elim Eq.symm
      fun h ↦ ((lt_min h (half_pos hl)).ne hs.symm).elim)
  exact ((half_pos hl).ne' ((show S z = l/2 from ite_eq_right hk).symm.trans hs)).elim

end Rays

end RobustWave
