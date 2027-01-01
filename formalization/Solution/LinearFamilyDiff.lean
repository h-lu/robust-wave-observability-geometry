module

public import Solution.Statement
public import Mathlib.Analysis.Calculus.MeanValue

/-! A calculus lemma for passing from pointwise differentiability of a family of linear functionals to operator-norm differentiability, with an explicit uniform differential. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

open Metric
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : F → E →L[ℝ] ℝ} {D : F → F →L[ℝ] E →L[ℝ] ℝ}
    {K : ℝ}

def PointDiff (T : F → E →L[ℝ] ℝ) (D : F → F →L[ℝ] E →L[ℝ] ℝ) :=
  ∀ x u, HasFDerivAt (fun z ↦ T z u) ((D x).flip u) x

theorem PointDiff.remainder (h : PointDiff T D) (d : F →L[ℝ] E →L[ℝ] ℝ)
    {s : Set F} (hs : Convex ℝ s) (hk : 0 ≤ K) (hb : ∀ z ∈ s, ‖D z - d‖ ≤ K)
    {x y : F} (hx : x ∈ s) (hy : y ∈ s) :
    ‖T y - T x - d (y-x)‖ ≤ K * ‖y-x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hh (z : F) : HasFDerivAt (fun z ↦ T z u - d z u) ((D z - d).flip u) z :=
    (h z u).sub (d.flip u).hasFDerivAt
  have hd : ∀ z ∈ s, ‖fderiv ℝ (fun z ↦ T z u - d z u) z‖ ≤ K * ‖u‖ := by
    intro z hz
    rw [(hh z).fderiv]
    exact ((D z - d).flip.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (by rw [ContinuousLinearMap.opNorm_flip]; exact hb _ hz) (norm_nonneg _))
  have h₀ := hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hh z).differentiableAt) hd hx hy
  simp only [map_sub,sub_apply]
  rw [sub_sub_sub_comm (T y u) (T x u),mul_right_comm]
  exact h₀

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem PointDiff.continuous (h : PointDiff T D) (hk : 0 ≤ K) (hb : ∀ x, ‖D x‖ ≤ K) :
    Continuous T := by
  have ht : LipschitzWith ⟨K,hk⟩ T := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    simpa only [zero_apply,sub_zero,NNReal.coe_mk] using! h.remainder 0
      convex_univ hk (fun z _ ↦ by
        rw [show D z - 0 = D z by ext v u; simp]
        exact hb z) (mem_univ y) (mem_univ x)
  exact ht.continuous

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem PointDiff.strong (h : PointDiff T D) (hd : Continuous D) (x : F) :
    HasFDerivAt T (D x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have h' : ∀ ε > 0, ∃ δ > 0, ∀ ⦃z⦄, dist z x < δ → dist (D z) (D x) < ε :=
    Metric.continuousAt_iff.mp (by exact hd.continuousAt : ContinuousAt D x)
  obtain ⟨δ,hδ,hb⟩ := h' ε hε
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine h.remainder (D x) (convex_ball _ _) hε.le (fun z hz ↦ ?_) (mem_ball_self hδ) hy
  exact (dist_eq_norm (D z) (D x)).ge.trans (hb hz).le

end WallSobolev

end RobustWave
