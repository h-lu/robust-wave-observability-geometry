module

public import Solution.PairStability
public import Solution.ClosedSums

/-! A separate reference form majorizing the squared product norm in arbitrary dimension. -/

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


section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}

def direct (A : TwoForm E) (B : TwoForm F) : TwoForm (E × F) :=
  A.bilinearComp (ContinuousLinearMap.fst ℝ E F) (ContinuousLinearMap.fst ℝ E F) +
  B.bilinearComp (ContinuousLinearMap.snd ℝ E F) (ContinuousLinearMap.snd ℝ E F)

theorem direct_apply (A : TwoForm E) (B : TwoForm F) (u v : E × F) :
    direct A B u v = A u.1 v.1 + B u.2 v.2 := rfl

theorem direct_separate (A : TwoForm E) (B : TwoForm F) : Sums.Separate (direct A B) := by
  intro v w
  simp [direct_apply]

theorem direct_bound {A : TwoForm E} {B : TwoForm F} (ha : ∀ x, ‖x‖^2 ≤ A x x)
    (hb : ∀ x, ‖x‖^2 ≤ B x x) (v : E × F) :
    ‖v‖^2 ≤ direct A B v v := by
  rw [direct_apply,Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h|h
  · rw [max_eq_right h]
    exact (hb v.2).trans (le_add_of_nonneg_left ((sq_nonneg _).trans (ha v.1)))
  rw [max_eq_left h]
  exact (ha v.1).trans (le_add_of_nonneg_right ((sq_nonneg _).trans (hb v.2)))
end

def euclid (d : ℕ) : TwoForm (Site d) := direct (innerSL ℝ) (innerSL ℝ)

theorem euclid_bound (v : Site d) : ‖v‖^2 ≤ euclid d v v :=
  direct_bound (by intro x; rw [innerSL_apply_apply,real_inner_self_eq_norm_mul_norm,sq])
    (by intro x; rw [innerSL_apply_apply,real_inner_self_eq_norm_mul_norm,sq]) v

theorem euclid_pos {v : Site d} (hv : v ≠ 0) : 0 < euclid d v v :=
  (sq_pos_of_pos (norm_pos_iff.mpr hv)).trans_le (euclid_bound v)

def both (d : ℕ) : TwoForm (Joint d) := direct (euclid d) (euclid d)

theorem both_bound (v : Joint d) : ‖v‖^2 ≤ both d v v :=
  direct_bound euclid_bound euclid_bound v

theorem both_sep (d : ℕ) : Sums.Separate (both d) := direct_separate _ _

end Rays

end RobustWave
