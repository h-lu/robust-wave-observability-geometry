module

public import Solution.FlatCovariant

/-! Arbitrary negative powers control each frozen covariant norm along the outer limit, uniformly over derivatives of fixed order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}

open StarFront
variable {f : ι → Flat d → ℝ}

theorem total_rapid {A : Type*} {s : Finset A} {g : A → ι → ℝ}
    (hg : ∀ a ∈ s, Rapid R (g a)) : Rapid R (fun i ↦ ∑ a ∈ s, g a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using! Rapid.zero R
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self ..)).add (ih fun _ hi ↦ hg _ (Finset.mem_insert_of_mem hi))

theorem tensor_bound (Ω : Set (Vec d)) (hf : Jets T 0 true f) (r : ℕ) :
    ∀ᶠ i in R.l, jetSize (flat Ω) (f i) r (T.atPt i).1 (T.atPt i).2 ≤ (R.ρ i)⁻¹ := by
  have hr : Rapid R (fun i ↦ ∑ a : Tuple d r, (tensorValue (f i) a (T.atPt i))^2) := by
    apply total_rapid (g:=fun a i ↦ (tensorValue (f i) a (T.atPt i))^2)
    intro a _
    have hh := (words_jets hf (List.ofFn (basisST ∘ a))).value.rap
    simp only [sq]
    exact hh.mul hh.poly
  filter_upwards [hr (-2),R.pos] with i hi hp
  rw [flat_size Ω (f i) r (T.atPt i),Real.sqrt_le_iff]
  exact ⟨inv_nonneg.mpr hp.le,((le_abs_self _).trans hi).trans_eq (by
    rw [zpow_neg,zpow_ofNat,inv_pow])⟩

theorem tensor_zero (P : Region d) {v : Flat d → ℝ} (hg : Glues (strip P) P.h v)
    (Ω : Set (Vec d)) {x : Flat d} (hx : x ∈ strip P) (he : P.h x ≤ 0) (r : ℕ) :
    jetSize (flat Ω) (byZero P.h v) r x.1 x.2 = 0 := by
  rw [flat_size Ω _ r x]
  simp only [tensorValue,hg.words hx,zero_else he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,Finset.sum_const_zero,sqrt_zero]

end Packet

end RobustWave
