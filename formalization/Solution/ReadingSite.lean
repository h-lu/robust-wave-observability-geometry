module

public import Solution.ReadingBound
public import Solution.ChoiceSites

/-! First derivative control in a small ball gives a site with all the short-distance bounds required for simultaneous choice. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}

namespace Budget
variable {j k : Jet n} {z y : Flat n} {δ : ℝ}

def Test (M : ℝ) (Y : Flat n → Jet n) (x : Flat n) :=
  ‖Y x‖ ≤ M ∧ ∀ y, dist y x ≤ 1/cost M →
    DifferentiableAt ℝ Y y ∧ ‖fderiv ℝ Y y‖ ≤ M

theorem diff (hj : ‖j‖ ≤ M) (hk : ‖k‖ ≤ M) (hd : ‖j-k‖ ≤ M*δ) (hδ : 0 ≤ δ) :
    ‖(reading j).row - (reading k).row‖ ≤ cost M*δ ∧
    |(reading j).Q - (reading k).Q| ≤ cost M*δ ∧
    ‖(reading j).q - (reading k).q‖ ≤ cost M*δ := by
  have hm := (norm_nonneg _).trans hj
  have he : 4*M*(M*δ) ≤ cost M*δ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (quad hm) hδ
  refine ⟨(norm_fst_le (j-k)).trans (hd.trans (mul_le_mul_of_nonneg_right (ge hm) hδ)),
    ?_,(q_diff hj hk hd).trans he⟩
  exact (quad_diff ((norm_snd_le j.1).trans ((norm_fst_le j).trans hj))
    ((norm_snd_le k.1).trans ((norm_fst_le k).trans hk))
    ((norm_snd_le (j-k).1).trans ((norm_fst_le (j-k)).trans hd))).trans he

theorem Test.variation {Y : Flat n → Jet n} (h : Test M Y z) (hd : dist z y ≤ 1/cost M) :
    ‖Y z-Y y‖ ≤ M*dist z y := by
  have hs : segment ℝ z y ⊆ closedBall z (1/cost M) :=
    (convex_closedBall ..).segment_subset (mem_closedBall_self (dist_nonneg.trans hd))
      (mem_closedBall.mpr (by rwa [dist_comm]))
  rw [dist_eq_norm]
  exact (convex_segment (𝕜:=ℝ) z y).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (h.2 _ (hs hx)).1) (fun x hx ↦ (h.2 _ (hs hx)).2)
    (right_mem_segment ..) (left_mem_segment ..)

theorem site {S : Set (Flat n)} {F : (I → ℝ) → Flat n → Jet n} (hm : 0 ≤ M)
    (hb : S ⊆ closedBall 0 (cost M))
    (hr : ∀ x ∈ S, Control (cost M) (fun u ↦ reading (F u x)))
    (ht : ∀ u ∈ cube I, ∀ x ∈ S, Test M (F u) x) :
    Site (cost M) S (fun x u ↦ reading (F u x)) where
  high := high hm
  ball := hb
  rich := hr
  bounds u hu x hx := bounds (ht u hu x hx).1
  lip u hu _ hx _ hy hd :=
    diff (ht u hu _ hx).1 (ht u hu _ hy).1 ((ht u hu _ hx).variation hd) dist_nonneg

end Budget

end Select

end RobustWave
