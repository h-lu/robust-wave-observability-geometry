module

public import Solution.SplitLower

/-! Linear and quadratic parts of a genuine closed-set test in local coordinates. -/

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

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}

variable {l : E →L[ℝ] ℝ} {H : TwoForm E} {U : Set E} {x : E}

def test (x : E) (l : E →L[ℝ] ℝ) (H : TwoForm E) (y : E) :=
  l (y-x) + H (y-x) (y-x) / 2

theorem test_reg (x : E) (l : E →L[ℝ] ℝ) (H : TwoForm E) : Sm (test x l H) := by
  have h : Sm (fun y ↦ y-x) := contDiff_id.sub contDiff_const
  exact (l.contDiff.comp h).add (((H.contDiff.comp h).clm_apply h).div_const _)

theorem test_df (x : E) (l : E →L[ℝ] ℝ) (H : TwoForm E) (y c : E) :
    fderiv ℝ (test x l H) y c = l c + (H c (y-x) + H (y-x) c) / 2 := by
  have hd := (affine_rate y c).sub_const x
  have h₁ := l.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have h₂ := (H.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd).clm_apply hd
  have he := (along (test_reg x l H).contDiffAt (x:=y) c).unique (h₁.fun_add (h₂.div_const 2))
  simpa only [Function.comp_apply,zero_smul,add_zero] using he

theorem test_first (x : E) (l : E →L[ℝ] ℝ) (H : TwoForm E) :
    fderiv ℝ (test x l H) x = l := ContinuousLinearMap.ext fun _ ↦ by simp [test_df]

theorem test_second (x : E) (l : E →L[ℝ] ℝ) (H : TwoForm E) (v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (test x l H) y v) x v = H v v := by
  have hr : SmAt (fun y ↦ fderiv ℝ (test x l H) y v) x :=
    (((test_reg x l H).fderiv_right (m:=∞) (by simp)).contDiffAt).clm_apply contDiffAt_const
  have he := along hr v
  have ht : (fun t : ℝ ↦ fderiv ℝ (test x l H) (x+t • v) v) =
      fun t : ℝ ↦ l v + t • H v v := by
    ext t
    rw [test_df,add_sub_cancel_left,map_smul H,smul_apply,map_smul,smul_eq_mul]
    ring
  rw [ht] at he
  exact he.unique (affine_rate (l v) (H v v))

theorem test_min (hl : Sums.Lower U x l H) : IsLocalMinOn (test x l H) U x := by
  filter_upwards [hl] with y hy
  change test x l H x ≤ test x l H y
  rwa [show test x l H x = 0 by simp [test]]

end Rays

end RobustWave
