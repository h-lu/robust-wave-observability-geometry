module

public import Solution.ReflectionValue
public import Solution.HalfEquation

/-! Differentiating the reflected series. A normal derivative raises the moment index by one and every tangential derivative leaves it unchanged. -/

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


def index (k : ℕ) (i : I) : ℕ := if i = 0 then k+1 else k

theorem axis_eq (p : Idx) (j : I) :
    dilate p (axis j) = (if j = 0 then slope p else 1) • axis j := by
  by_cases h : j = 0
  · subst j; simp [dilate_formula,axis]
  simp [dilate_formula,axis,h,Ne.symm h]

def part (k : ℕ) (f : V → ℝ) (p : Idx) (x : V) : V →L[ℝ] ℝ :=
  weight k p • (fderiv ℝ f (dilate p x)).comp (dilate p)

theorem part_apply (k : ℕ) (f : V → ℝ) (p : Idx) (x : V) (j : I) :
    part k f p x (axis j) = weight (index k j) p * dd f j (dilate p x) := by
  rw [part,smul_apply,ContinuousLinearMap.comp_apply,axis_eq,map_smul]
  simp only [smul_eq_mul,index,dd,EuclideanSpace.basisFun_apply,axis]
  split
  · rw [next,mul_assoc]
  rw [one_mul]

theorem dilation_bound (m : ℕ) (p : Idx) :
    ‖(dilate p : Vec (m+1) →L[ℝ] Vec (m+1))‖ ≤ |slope p| * (‖tangent m‖ + ‖normal m‖) := by
  unfold dilate
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,mul_add]
  exact add_le_add_left (le_mul_of_one_le_left (norm_nonneg _) (slope_abs p)) _

theorem part_bound (k : ℕ) (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (p : Idx) (x : V) :
    ‖part k f p x‖ ≤ |weight (k+1) p| * (M * (‖tangent m‖ + ‖normal m‖)) := by
  have hM := (norm_nonneg _).trans (hf x)
  rw [part,norm_smul,Real.norm_eq_abs,next,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul (hf _) (dilation_bound m p) (norm_nonneg _) hM)) (abs_nonneg _)).trans_eq ?_
  ring

theorem outside_diff (k : ℕ) (hf : Sm f) (hc : HasCompactSupport f) (x : V) :
    HasFDerivAt (outside k f) (∑' p, part k f p x) x ∧
      Summable (fun p ↦ part k f p x) := by
  obtain ⟨M,hM⟩ := (hf.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((hc.fderiv ℝ).norm)
  have hb : ∀ p z, ‖part k f p z‖ ≤ |weight (k+1) p| * (M * (‖tangent m‖ + ‖normal m‖)) :=
    part_bound k (fun z ↦ hM (mem_range_self z))
  have hs := (absolute (k+1)).mul_right (M * (‖tangent m‖ + ‖normal m‖))
  refine ⟨?_,Summable.of_norm_bounded hs (fun p ↦ hb p x)⟩
  obtain ⟨L,hL⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  refine hasFDerivAt_tsum (f:=fun p z ↦ weight k p * f (dilate p z))
    hs ?_ hb (sum_at k (fun y _ ↦ hL (mem_range_self y)) (x:=0) le_rfl) x
  intro p z
  exact (((hf.differentiable (by simp) _).hasFDerivAt.comp z
    (dilate p).hasFDerivAt).const_smul (weight k p))

theorem outside_axis (k : ℕ) (hf : Sm f) (hc : HasCompactSupport f) (x : V) (j : I) :
    fderiv ℝ (outside k f) x (axis j) = outside (index k j) (dd f j) x := by
  obtain ⟨hd,hs⟩ := outside_diff k hf hc x
  rw [hd.fderiv]
  refine ((ContinuousLinearMap.apply ℝ ℝ (axis j)).map_tsum hs).trans ?_
  exact tsum_congr fun p ↦ part_apply k f p x j

end Reflect

end RobustWave
