module

public import Solution.JetNorms

/-! Polynomial thresholds along tests. Passing to the least integral threshold gives a canonical choice independent of the filter. -/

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

theorem Thin.pick (h : Thin R) {F : ι → X → Prop} (hF : ∀ᶠ i in R.l, ∃ x, F i x) :
    ∃ u : ι → X, ∀ᶠ i in R.l, F i (u i) := by
  classical
  have := h.live
  obtain ⟨_,x,_⟩ := hF.exists
  let u := fun i ↦ if hi : ∃ x, F i x then hi.choose else x
  refine ⟨u,?_⟩
  filter_upwards [hF] with i hi
  simpa only [u,dite_eq_left hi] using hi.choose_spec

def Affordable (R : Scale ι) (p : ι → ℝ → Prop) :=
  ∃ a : ι → ℝ, Poly R a ∧ ∀ᶠ i in R.l, p i (a i)

def Raises (p : ι → ℝ → Prop) := ∀ i s t, s ≤ t → p i s → p i t

def available (f : ℝ → Prop) := ∃ n : ℕ, f n
open scoped Classical in
def least (f : ℝ → Prop) : ℕ := if h : available f then Nat.find h else 0

theorem available.spec {f : ℝ → Prop} (h : available f) : f (least f) := by
  classical
  rw [least,dite_eq_left h]
  exact Nat.find_spec h

theorem available.min {f : ℝ → Prop} (h : available f) {n : ℕ} (hn : f n) :
    least f ≤ n := by
  classical
  rw [least,dite_eq_left h]
  exact Nat.find_min' h hn

theorem poly_abs (ha : Poly R a) : Poly R (fun i ↦ |a i|) := ha.mono (by simp)

theorem poly_max (ha : Poly R a) (hb : Poly R b) :
    Poly R (fun i ↦ max (a i) (b i)) := by
  apply ((poly_abs ha).add (poly_abs hb)).mono
  filter_upwards with i
  rw [Pi.add_apply]
  apply le_trans _ (le_abs_self _)
  rcases le_total (a i) (b i) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (abs_nonneg _)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)

theorem Affordable.and (hp : Affordable R p) (hq : Affordable R q) (h₁ : Raises p)
    (h₂ : Raises q) : Affordable R (fun i K ↦ p i K ∧ q i K) := by
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨b,hb,g⟩ := hq
  refine ⟨_,poly_max ha hb,?_⟩
  filter_upwards [h,g] with i hi gi
  exact ⟨h₁ i _ _ (le_max_left ..) hi,h₂ i _ _ (le_max_right ..) gi⟩

theorem Affordable.mono (hp : Affordable R p) (h : ∀ᶠ i in R.l, ∀ K, p i K → q i K) :
    Affordable R q := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨_,ha,(h.and he).mono fun _ hi ↦ hi.1 _ hi.2⟩

theorem Affordable.canonical (hp : Affordable R p) (h : Raises p) :
    (∀ᶠ i in R.l, available (p i)) ∧ Poly R (fun i ↦ (least (p i) : ℝ)) := by
  obtain ⟨a,ha,he⟩ := hp
  have hh := he.mono fun i hi ↦ h i _ _ ((le_abs_self _).trans (Nat.le_ceil _)) hi
  have hu : ∀ᶠ i in R.l, available (p i) := hh.mono fun _ hi ↦ ⟨_,hi⟩
  refine ⟨hu,((poly_abs ha).add (Poly.const R 1)).mono ?_⟩
  filter_upwards [hu,hh] with i hi he
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ((Nat.cast_le.mpr (hi.min he)).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le).trans
    (le_abs_self _)

def ceiling (R : Scale ι) (i : ι) := R.ρ i ^ ⌈R.ρ i⌉₊
theorem below_ceiling (ha : Poly R a) : ∀ᶠ i in R.l, a i ≤ ceiling R i := by
  obtain ⟨k,hk⟩ := ha
  filter_upwards [hk,R.one,R.large.eventually (eventually_ge_atTop (k:ℝ))] with i hi hr hh
  apply ((le_abs_self _).trans hi).trans
  rw [ceiling,←zpow_natCast]
  apply zpow_le_zpow_right₀ hr
  exact_mod_cast hh.trans (Nat.le_ceil _)

end Packet

end RobustWave
