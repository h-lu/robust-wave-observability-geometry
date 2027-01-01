module

public import Solution.SlopeExpansion

/-! The contact slopes are Lipschitz on their closed contact set. The resulting second differential is nonpositive on every vector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


open scoped NNReal
theorem Touched.lipschitz (h : Touched f g S C) (hc : 0 ≤ C) :
    LipschitzOnWith (6*C).toNNReal g S := by
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity)]
  by_cases he : x = y
  · simp [he]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let z := x+‖x-y‖ • v
  have hzx : ‖z-x‖ = ‖x-y‖ := by simp [z,norm_smul,hv]
  have hzy : ‖z-y‖ ≤ 2 * ‖x-y‖ := by
    simpa only [dist_eq_norm,hzx,two_mul] using dist_triangle z x y
  have h₁ := h x hx z
  have h₂ := h y hy z
  have h₃ := h y hy x
  rw [hzx] at h₁
  replace h₂ := h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hzy 2) hc)
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ hd
  rw [←abs_of_pos hd,←abs_mul]
  have ha := abs_le.mp h₁
  have hb := abs_le.mp h₂
  have hc' := abs_le.mp h₃
  simp only [z,add_sub_cancel_left,map_sub,map_add,map_smul,smul_eq_mul,sub_apply,
    abs_norm] at ha hb hc' ⊢
  rw [abs_le]
  constructor <;> linarith

def Above (f : E → ℝ) (x : E) (p : E →L[ℝ] ℝ) :=
  ∀ y, f y - f x - p (y-x) ≤ 0

theorem Expansion.nonpos (h : Expansion f p x L) (ha : Above f x p) (v : E) : L v v ≤ 0 := by
  have hl : Tendsto (fun t ↦ Remainder f p x L t v + L v v/2) (𝓝[>] 0)
      (𝓝 (0 + L v v/2)) := (h.ray v).add tendsto_const_nhds
  have hle : 0 + L v v/2 ≤ 0 := by
    apply le_of_tendsto hl
    filter_upwards with t
    rw [Remainder,sub_add_cancel]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    simpa [smul_eq_mul] using ha (x+t • v)
  linarith

theorem Above.unique (hq : Above f x q)
    (hl : ∀ y, -C*‖y-x‖^2 ≤ f y - f x - p (y-x)) : p = q := by
  have h (v : E) : (p-q) v ≤ 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ (p-q) v - C*t*‖v‖^2) (𝓝[>] 0) (𝓝 ((p-q) v)) := by
      simpa using ((show Continuous (fun t : ℝ ↦ (p-q) v - C*t*‖v‖^2) by fun_prop).tendsto
        0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have h₁ := hq (x+t • v)
    have h₂ := hl (x+t • v)
    simp only [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht',sub_apply] at h₁ h₂ ⊢
    apply le_of_mul_le_mul_left _ ht'
    linarith
  apply sub_eq_zero.mp
  ext v
  exact le_antisymm (h v) (by simpa using h (-v))

end Sums

end RobustWave
