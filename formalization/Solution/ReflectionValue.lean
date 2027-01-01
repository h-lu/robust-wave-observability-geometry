module

public import Solution.ReflectionMoments
public import Solution.HalfRepresent

/-! Reflection with fixed moment weights. The extensions use only the positive half-space, and their supremum bounds have constants independent of the function. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Reflect

open Metric Real TopologicalSpace
open scoped Matrix
variable {k n : ℕ}

variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "Sm" => ContDiff ℝ ∞
local notation "D₊" => WallSobolev.closedHalf m
open WallSobolev
variable {f g : Vec (m+1) → ℝ} {x : Vec (m+1)} {j : Fin (m+1)} {M : ℝ}


variable (m) in
def normal : V →L[ℝ] V := (EuclideanSpace.proj 0).smulRight (axis 0)
variable (m) in
def tangent : V →L[ℝ] V := ContinuousLinearMap.id ℝ _ - normal m

def dilate (p : Idx) : V →L[ℝ] V := tangent m + slope p • normal m

theorem dilate_formula (p : Idx) (x : V) :
    dilate p x = (x - x 0 • axis 0) + slope p • (x 0 • axis 0) := rfl

theorem dilate_mem (p : Idx) (hx : x 0 ≤ 0) : dilate p x ∈ D₊ := by
  change 0 ≤ dilate p x 0
  rw [dilate_formula]
  simpa [axis] using mul_nonneg_of_nonpos_of_nonpos
    ((slope_neg p).trans (by norm_num : (-1:ℝ) ≤ 0)) hx

theorem dilate_fixed (p : Idx) (hx : x 0 = 0) : dilate p x = x := by
  simp [dilate_formula,hx]

def outside (k : ℕ) (f : V → ℝ) (x : V) := ∑' p, weight k p * f (dilate p x)
def extend (k : ℕ) (f : V → ℝ) (x : V) := if 0 ≤ x 0 then f x else outside k f x

theorem positive (k : ℕ) (f : V → ℝ) (hx : x ∈ D₊) : extend k f x = f x := ite_eq_left hx

theorem negative (k : ℕ) (f : V → ℝ) (hx : x 0 ≤ 0) : extend k f x = outside k f x := by
  by_cases h : 0 ≤ x 0
  · have hh := le_antisymm hx h
    simp only [extend,ite_eq_left h,outside,dilate_fixed _ hh,tsum_mul_right,moment,one_mul]
  exact ite_eq_right h

theorem extend_congr (k : ℕ) (he : EqOn f g D₊) : extend k f = extend k g := by
  funext x
  by_cases hx : 0 ≤ x 0
  · rw [positive _ _ hx,positive _ _ hx,he hx]
  have hh := le_of_not_ge hx
  rw [negative _ _ hh,negative _ _ hh]
  exact tsum_congr fun p ↦ congrArg (weight k p * ·) (he (dilate_mem p hh))

theorem sum_at (k : ℕ) (hf : ∀ y ∈ D₊, ‖f y‖ ≤ M) (hx : x 0 ≤ 0) :
    Summable fun p ↦ weight k p * f (dilate p x) := by
  apply Summable.of_norm_bounded ((absolute k).mul_right M)
  intro p
  rw [norm_mul,Real.norm_eq_abs (weight k p)]
  exact mul_le_mul_of_nonneg_left (hf _ (dilate_mem p hx)) (abs_nonneg _)

theorem extend_bound (k : ℕ) (hf : ∀ y ∈ D₊, ‖f y‖ ≤ M) (x : V) :
    ‖extend k f x‖ ≤ (1+budget k) * M := by
  have hM := (norm_nonneg _).trans (hf 0 (le_refl (0:ℝ)))
  rcases le_total 0 (x 0) with hx|hx
  · rw [positive _ _ hx]
    exact (hf x hx).trans (le_mul_of_one_le_left hM (le_add_of_nonneg_right (budget_nonneg k)))
  rw [negative _ _ hx]
  refine (norm_tsum_le_tsum_norm (sum_at k hf hx).norm).trans ?_
  rw [add_mul,one_mul]
  refine le_add_of_nonneg_of_le hM ?_
  rw [budget,←tsum_mul_right]
  apply (sum_at k hf hx).norm.tsum_le_tsum _ ((absolute k).mul_right M)
  intro p
  rw [norm_mul,Real.norm_eq_abs (weight k p)]
  exact mul_le_mul_of_nonneg_left (hf _ (dilate_mem p hx)) (abs_nonneg _)

theorem extend_add (k : ℕ) (hf : ∀ y ∈ D₊, ‖f y‖ ≤ M)
    {L : ℝ} (hg : ∀ y ∈ D₊, ‖g y‖ ≤ L) : extend k (f+g) = extend k f + extend k g := by
  funext x
  rw [Pi.add_apply]
  rcases le_total 0 (x 0) with hx|hx
  · rw [positive _ _ hx,positive _ _ hx,positive _ _ hx,Pi.add_apply]
  rw [negative _ _ hx,negative _ _ hx,negative _ _ hx]
  simp only [outside,Pi.add_apply,mul_add]
  exact (sum_at k hf hx).tsum_add (sum_at k hg hx)

theorem extend_smul (k : ℕ) (a : ℝ) (f : V → ℝ) : extend k (a • f) = a • extend k f := by
  funext x
  simp only [extend,Pi.smul_apply,smul_eq_mul,outside]
  split
  · rfl
  rw [←tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_left_comm ..

end Reflect

end RobustWave
