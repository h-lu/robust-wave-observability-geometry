module

public import Solution.PatternLift
public import Mathlib.LinearAlgebra.Lagrange

/-! Five equally spaced samples recover every quartic at one. The cost grows at most like the inverse fourth power of the spacing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}

open Polynomial
def grid (i : Fin 5) : ℝ := i.val
def factor (r : ℝ) (i : Fin 5) :=
  (Lagrange.basis Finset.univ grid i).eval r⁻¹

theorem grid_le (i : Fin 5) : |grid i| ≤ 4 := by
  unfold grid
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show i.val ≤ 4 by omega)

theorem grid_sep {i j : Fin 5} (h : i ≠ j) : 1 ≤ |grid i-grid j| := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le.mpr (by unfold grid; exact_mod_cast (show 1+i.val ≤ j.val by omega))).trans
      (le_abs_self _)
  · exact (le_sub_iff_add_le.mpr (by unfold grid; exact_mod_cast (show 1+j.val ≤ i.val by omega))).trans
      (le_abs_self _)

theorem factors (hr : 0 < r) (i : Fin 5) : |factor r i| ≤ (r⁻¹+4)^4 := by
  unfold factor Lagrange.basis
  rw [Polynomial.eval_prod,Finset.abs_prod]
  apply le_trans (b := ∏ _j ∈ Finset.univ.erase i, (r⁻¹+4))
  · refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
    have hs := grid_sep (Finset.mem_erase.mp hj).1.symm
    simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,abs_mul,abs_inv]
    apply (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hs)).trans
    exact (abs_sub _ _).trans (add_le_add (abs_of_pos (inv_pos.mpr hr)).le (grid_le j))
  · simp [Finset.card_erase_of_mem]

theorem moment (hr : 0 < r) {k : ℕ} (hk : k ≤ 4) :
    (∑ i : Fin 5, factor r i * (r*grid i)^k) = 1 := by
  have hinj : InjOn grid ↑(Finset.univ : Finset (Fin 5)) := by
    intro i _ j _ h
    exact Fin.ext (Nat.cast_injective (R := ℝ) h)
  have hdeg : ((X:ℝ[X])^k).degree < ((Finset.univ : Finset (Fin 5)).card:WithBot ℕ) := by
    rw [degree_X_pow]; simpa using (show k < 5 by omega)
  have he := congrArg (fun p : ℝ[X] ↦ p.eval r⁻¹) (Lagrange.eq_interpolate hinj hdeg)
  simp only [eval_pow,eval_X,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at he
  calc
    _ = r^k * (r⁻¹)^k := by
      conv_rhs => rw [he,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      unfold factor; ring
    _ = 1 := by rw [← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]

end Select

end RobustWave
