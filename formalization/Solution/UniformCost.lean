module

public import Solution.PolynomialCost

/-! Uniformization of a monotone bound. If a band has no finite bound, or if its least bound grows too quickly, select a point witnessing this along the given ultrafilter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {p q : ι → ℝ → Prop} {a b : ι → ℝ} {X : Type*}

variable {D : ι → Set X} {F : ι → X → ℝ → Prop}

theorem Thin.uniform (h : Thin R) (hm : ∀ i x s t, s ≤ t → F i x s → F i x t)
    (ht : ∀ u : ι → X, (∀ᶠ i in R.l, u i ∈ D i) → Affordable R (fun i ↦ F i (u i))) :
    Affordable R (fun i K ↦ ∀ x ∈ D i, F i x K) := by
  classical
  let p := fun i K ↦ ∀ x ∈ D i, F i x K
  have live := h.live
  have grow : Raises p := fun i s t hst hs x hx ↦ hm i x s t hst (hs x hx)
  have fail (a : ι → ℝ) (ha : ∀ᶠ i in R.l, ¬p i (a i)) :
      ∃ b : ι → ℝ, Poly R b ∧ ∀ᶠ i in R.l, a i < b i := by
    have hh : ∀ᶠ i in R.l, ∃ x ∈ D i, ¬F i x (a i) := by
      filter_upwards [ha] with i hi
      unfold p at hi
      push Not at hi
      exact hi
    obtain ⟨u,hu⟩ := h.pick hh
    obtain ⟨b,hb,he⟩ := ht u (hu.mono fun _ hi ↦ hi.1)
    refine ⟨b,hb,?_⟩
    filter_upwards [hu,he] with i hi he
    exact lt_of_not_ge fun hg ↦ hi.2 (hm _ _ _ _ hg he)
  have hv : ∀ᶠ i in R.l, available (p i) := by
    rcases h.split (fun i ↦ p i (ceiling R i)) with ha|ha
    · exact ha.mono fun _ hi ↦ ⟨_,grow _ _ _ (Nat.le_ceil _) hi⟩
    · obtain ⟨b,hb,he⟩ := fail _ ha
      obtain ⟨_,h₁,h₂⟩ := (he.and (below_ceiling hb)).exists
      exact (h₁.not_ge h₂).elim
  rcases h.split (fun i ↦ p i 0) with hz|hz
  · exact ⟨_,Poly.const R 0,hz⟩
  let a := fun i ↦ ((least (p i) - 1 : ℕ):ℝ)
  have hn : ∀ᶠ i in R.l, ¬p i (a i) := by
    filter_upwards [hv,hz] with i hi hi'
    have hp : 0 < least (p i) := by
      by_contra! hh
      have h' := hi.spec
      rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero] at h'
      exact hi' h'
    exact fun he ↦ (Nat.sub_lt hp Nat.one_pos).not_ge (hi.min he)
  obtain ⟨b,hb,he⟩ := fail a hn
  refine ⟨fun i ↦ (least (p i):ℝ),?_,hv.mono fun _ hi ↦ hi.spec⟩
  apply (hb.add (Poly.const R 1)).mono
  filter_upwards [he] with i hi
  rw [abs_of_nonneg (Nat.cast_nonneg _),Pi.add_apply]
  apply le_trans _ (le_abs_self _)
  have hh : (least (p i) : ℝ) ≤ a i+1 := by
    unfold a
    exact_mod_cast (show least (p i) ≤ least (p i)-1+1 by omega)
  linarith only [hh,hi]

theorem affordable_le (ha : Poly R a) : Affordable R (fun i K ↦ a i ≤ K) :=
  ⟨a,ha,Eventually.of_forall fun _ ↦ le_rfl⟩

theorem Thin.uniform_le (h : Thin R) {f : ι → X → ℝ}
    (ht : ∀ u : ι → X, (∀ᶠ i in R.l, u i ∈ D i) → Poly R (fun i ↦ f i (u i))) :
    Affordable R (fun i K ↦ ∀ x ∈ D i, f i x ≤ K) :=
  h.uniform (fun _ _ _ _ h₁ h₂ ↦ h₂.trans h₁) fun u hu ↦ affordable_le (ht u hu)

end Packet

end RobustWave
