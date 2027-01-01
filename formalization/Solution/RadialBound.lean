module

public import Solution.RadialRows

/-! Uniform second order estimate near a diagonal by Taylor expansion with moving basepoint. -/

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

theorem local_taylor {f : E → F} (h : ContDiffAt ℝ 2 f a) :
    ∃ K > (0:ℝ), ∀ᶠ z : E × E in 𝓝 (a,a),
      ‖f z.2 - f z.1 - fderiv ℝ f z.1 (z.2 - z.1)‖ ≤ K * ‖z.2 - z.1‖ ^ 2 := by
  obtain ⟨K,s,hs,hk⟩ := (h.fderiv_right (m:=1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (h.eventually (by simp)))
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  filter_upwards [continuousAt_fst.eventually (ball_mem_nhds a hr),
    continuousAt_snd.eventually (ball_mem_nhds a hr)] with z hx hy
  have hm := (convex_ball a r).segment_subset hx hy
  have hb (w) (hw : w ∈ segment ℝ z.1 z.2) :
      ‖fderiv ℝ f w - fderiv ℝ f z.1‖ ≤ ((K:ℝ)+1) * ‖z.2 - z.1‖ :=
    (hk.norm_sub_le (hs' (hm hw)).1 (hs' hx).1).trans
      (mul_le_mul (by linarith) (norm_sub_le_of_mem_segment hw) (norm_nonneg _) (by positivity))
  rw [sq,←mul_assoc]
  exact (convex_segment z.1 z.2).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw ↦ (show ContDiffAt ℝ 2 f w from (hs' (hm hw)).2).differentiableAt (by norm_num)) hb
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)

theorem local_taylor_zero {f : E → F} (h : ContDiffAt ℝ 2 f a) :
    ∃ K > (0:ℝ), ∀ᶠ z : E × E in 𝓝 (a,a), f z.1 = 0 → fderiv ℝ f z.1 = 0 →
      ‖f z.2‖ ≤ K * ‖z.2 - z.1‖ ^ 2 := by
  obtain ⟨K,hk,he⟩ := local_taylor h
  refine ⟨K,hk,he.mono fun z hz hu hd ↦ ?_⟩
  simpa [hu,hd] using hz

set_option synthInstance.maxHeartbeats 80000 in
theorem diagonal_bound {T : E × E → TwoForm F} {U : E × E → F}
    (h : ∀ᶠ b in 𝓝 (a,a), Radial T U b)
    (h0 : ∀ᶠ b in 𝓝 a, U (b,b) = 0 ∧ Function.Surjective (fderiv ℝ U (b,b))) :
    ∃ K > (0:ℝ), ∀ᶠ z in 𝓝 (a,a), ‖T z‖ ≤ K * ‖z.2 - z.1‖^2 := by
  have ht := h.self_of_nhds.1
  obtain ⟨K,hK,he⟩ := local_taylor_zero (ht.of_le (m:=2) (by simp))
  refine ⟨K,hK,?_⟩
  have hf : Tendsto (fun z : E × E ↦ (z.1,z.1)) (𝓝 (a,a)) (𝓝 (a,a)) :=
    continuousAt_fst.prodMk_nhds continuousAt_fst
  filter_upwards [continuousAt_fst.eventually h0,hf.eventually h.eventually_nhds,
    (hf.prodMk_nhds tendsto_id).eventually he] with z hz hh hh'
  obtain ⟨hu,hd⟩ := radial_jet hh hz.1 hz.2
  simpa [Prod.norm_def] using hh' hu hd

end Rays

end RobustWave
