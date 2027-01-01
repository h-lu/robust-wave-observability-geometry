module

public import Solution.Superpose

/-! The number of summands may grow polynomially. Choosing a maximal term independently for each derivative avoids any uniform differentiability order assumption. -/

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
variable {α : Type*} {e : ℤ} {c : Bool} {A : ι → Finset α}

theorem moving_grade (ha : Poly R (fun i ↦ ((A i).card:ℝ))) {f : ι → α → ℝ}
    (h : ∀ u : ι → α, Grade W e c (fun i ↦ f i (u i))) :
    Grade W e c (fun i ↦ ∑ j ∈ A i, f i j) := by
  classical
  rcases isEmpty_or_nonempty α with hα|hα
  · simpa [Finset.eq_empty_of_isEmpty] using! Grade.zero W e c
  have hh (i) : ∃ j, ∀ k ∈ A i, |f i k| ≤ |f i j| := by
    rcases (A i).eq_empty_or_nonempty with he|he
    · exact ⟨Classical.choice hα, by simp [he]⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image _ (fun k ↦ |f i k|) he
    exact ⟨j,hj⟩
  choose u hu using hh
  have hv := (Grade.plain ha W).mul (h u)
  rw [zero_add,Bool.false_or] at hv
  apply grade_mono hv
  apply Eventually.of_forall
  intro i
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (A i) (fun j ↦ |f i j|) _ (hu i)

theorem delta_sum {s : Finset α} {f : α → Flat d → ℝ} (h : ∀ j ∈ s, Sm (f j)) (v : Flat d) :
    δ v (∑ j ∈ s, f j) = ∑ j ∈ s, δ v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact δ_const 0 v
  | insert j s hj ih =>
    have hs (k) (hk : k ∈ s) := h k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hj,Finset.sum_insert hj,δ_add (h j (by simp)) (smooth_sum hs),ih hs]

theorem moving_jets (ha : Poly R (fun i ↦ ((A i).card:ℝ))) {F : ι → α → Flat d → ℝ}
    (hs : ∀ i j, Sm (F i j)) (h : ∀ u : ι → α, Jets T e c (fun i ↦ F i (u i))) :
    Jets T e c (fun i ↦ ∑ j ∈ A i, F i j) := by
  intro n
  induction n generalizing F
  all_goals
    have hr : T.smooth (fun i ↦ ∑ j ∈ A i, F i j) :=
      Eventually.of_forall fun i ↦ Kernel.local_flat (smooth_sum (fun j _ ↦ hs i j)) _
    have hv : Grade W e c (T.get fun i ↦ ∑ j ∈ A i, F i j) := by
      unfold Track.get; simp only [Finset.sum_apply]
      exact moving_grade ha (f:=fun i j ↦ F i j (T.atPt i)) fun u ↦ (h u).value
    try exact ⟨hr,hv⟩
  rename_i n ih
  apply Bound.grow hr hv
  intro v
  rw [dir_eq]
  simp_rw [delta_sum (fun _ _ ↦ hs _ _) v]
  exact ih (fun i j ↦ δ_reg (hs i j) v) (fun u ↦ (h u).next v)

theorem kg_reg {f : Flat d → ℝ} (hf : Sm f) (Ω : Set (Vec d)) (N : ℝ) :
    Sm (kg Ω N f) := by
  have he : Lorentz.box (flat Ω) f = Layers.scalarBox f := by
    funext z; rw [←Aperture.Cut.scalar_pde Ω hf]
  rw [kg,defect,he]
  exact (Layers.scalar_reg hf).sub (contDiff_const.mul hf)

end Packet

end RobustWave
