module

public import Solution.FootTransport

/-! Strict first derivatives give two-point comparisons throughout a neighborhood, with possible moving parameters. -/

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

variable {f : E → ℝ} {v : E}

theorem germ_increase (hf : ContDiffAt ℝ 1 f a) (hv : 0 < fderiv ℝ f a v) :
    ∀ᶠ z in 𝓝 (a,a), ∀ s : ℝ, 0 < s → z.1 - z.2 = s • v → f z.2 < f z.1 := by
  let L := fderiv ℝ f a
  let r := L v / (‖v‖+1)
  have hr : 0 < r := div_pos hv (by positivity)
  have he : r * ‖v‖ < L v := by
    have hh : r * (‖v‖+1) = L v := div_mul_cancel₀ _ (by positivity)
    linarith
  have hd := hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  filter_upwards [hd.isLittleO.def hr] with z hz
  intro s hs h
  change ‖f z.1 - f z.2 - L (z.1-z.2)‖ ≤ r * ‖z.1-z.2‖ at hz
  rw [h,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs] at hz
  nlinarith only [(abs_le.mp hz).1,mul_lt_mul_of_pos_left he hs]

theorem fiber_monotone {f : E × ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 1 f (a,t))
    (hv : 0 < fderiv ℝ f (a,t) (0,1)) :
    ∀ᶠ z in 𝓝 (a,t), (t ≤ z.2 → f (z.1,t) ≤ f z) ∧ (z.2 ≤ t → f z ≤ f (z.1,t)) := by
  have hh := germ_increase hf hv
  have ht : Tendsto (fun z : E × ℝ ↦ (z.1,t)) (𝓝 (a,t)) (𝓝 (a,t)) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  filter_upwards [(tendsto_id.prodMk_nhds ht).eventually hh,
    (ht.prodMk_nhds tendsto_id).eventually hh] with z h₁ h₂
  rcases z with ⟨y,s⟩
  constructor
  · intro h
    rcases h.eq_or_lt with rfl|hs
    · exact le_rfl
    exact (h₁ (s-t) (sub_pos.mpr hs) (by simp [Prod.mk_sub_mk,Prod.smul_mk])).le
  intro h
  rcases h.eq_or_lt with rfl|hs
  · exact le_rfl
  exact (h₂ (t-s) (sub_pos.mpr hs) (by simp [Prod.mk_sub_mk,Prod.smul_mk])).le

end Rays

end RobustWave
