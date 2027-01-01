module

public import Solution.JetSize
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Control of a product at all orders up to two using the Leibniz bounds in Mathlib. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {d : ℕ}
local notation "V" => Vec d
variable {f : Vec d → ℝ} {y : Vec d}


variable {a : Vec d → ℝ}

theorem twoJetNorm_cont (hf : ContDiff ℝ ∞ f) : Continuous (twoJetNorm f) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  have h' := h.fderiv_right (m := ∞) (by simp)
  exact (hf.continuous.norm.add h.continuous.norm).add h'.continuous.norm

theorem twoJetNorm_dom (f : V → ℝ) (y : V) {j : ℕ} (hj : j ≤ 2) :
    ‖iteratedFDeriv ℝ j f y‖ ≤ twoJetNorm f y := by
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact twoJetNorm_value _ _
  · rw [norm_iteratedFDeriv_one]
    exact twoJetNorm_first _ _
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]
  exact twoJetNorm_second _ _

theorem twoJetNorm_mul (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (y : V) :
    twoJetNorm (a * f) y ≤ 7 * twoJetNorm a y * twoJetNorm f y := by
  have h (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n (a*f) y‖ ≤
      2^n * twoJetNorm a y * twoJetNorm f y := by
    refine (norm_iteratedFDeriv_mul_le ha hf y (n := n) (by simp)).trans ?_
    have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2^n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← hsum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    gcongr
    · exact mul_nonneg (Nat.cast_nonneg _) (twoJetNorm_nonneg _ _)
    · exact twoJetNorm_dom a y (by omega)
    · exact twoJetNorm_dom f y (by omega)
  rw [twoJetNorm_iter (a*f),Pi.add_apply,Pi.add_apply]
  exact (add_le_add (add_le_add (h 0 (by decide)) (h 1 (by decide)))
    (h 2 (by decide))).trans_eq (by ring)

end RobustWave
