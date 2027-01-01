module

public import Solution.SumTransfer

/-! Reduction of a relative minimum to a local quadratic inequality in the norm of the fixed coordinates. -/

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


theorem line_remainder (h : ContDiffAt ℝ 2 f x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u : E in 𝓝 0,
      |f (x+u) - f x - fderiv ℝ f x u - fderiv ℝ (fderiv ℝ f) x u u / 2| ≤ δ * ‖u‖^2 := by
  let p := fderiv ℝ f x
  let H := fderiv ℝ (fderiv ℝ f) x
  have hp : HasFDerivAt (fderiv ℝ f) H x :=
    ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp
    ((h.eventually (by simp)).and (hp.isLittleO.def hd))
  filter_upwards [ball_mem_nhds (0:E) hr] with u hu
  rw [mem_ball,dist_zero_right] at hu
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x + t • u ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hu
  let F := fun t : ℝ ↦ f (x+t • u) - t * p u - t^2 * (H u u/2)
  let D := fun t : ℝ ↦ (fderiv ℝ f (x+t • u) - p - H (t • u)) u
  have hD (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have ht' := (hh (hmem t ht)).1
    have hv : HasDerivAt (fun t : ℝ ↦ x+t • u) u t := by
      simpa using ((hasDerivAt_id' t).smul_const u).const_add x
    have he := (ht'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hv
    convert (he.sub ((hasDerivAt_id' t).mul_const (p u))).sub
      (((hasDerivAt_id' t).pow 2).mul_const (H u u/2)) using 1
    · ext s
      simp [F]
    simp [D]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hD _ (Ioo_subset_Icc_self ht))
  have h₁ := (hh (hmem t (Ioo_subset_Icc_self ht))).2
  simp only [add_sub_cancel_left] at h₁
  have h₂ : ‖t • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have h₃ : |D t| ≤ δ * ‖u‖^2 := by
    refine ((fderiv ℝ f (x+t • u)-p-H (t • u)).le_opNorm u).trans ?_
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁.trans
      (mul_le_mul_of_nonneg_left h₂ hd.le)) (norm_nonneg _)
  rw [he] at h₃
  simp only [F,one_smul,zero_smul,one_mul,one_pow,
    zero_mul,sub_zero,add_zero,div_one] at h₃
  convert h₃ using 2
  unfold p H
  ring

theorem local_bound (h : ContDiffAt ℝ 2 f x) (hm : IsLocalMinOn f S x)
    {Q : Bi E} (hc : ∀ v, ‖v‖^2 ≤ Q v v) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝[S] x, -fderiv ℝ f x (y-x) ≤
      fderiv ℝ (fderiv ℝ f) x (y-x) (y-x) / 2 + δ*Q (y-x) (y-x) := by
  have ht : Tendsto (fun y ↦ y-x) (𝓝[S] x) (𝓝 (0:E)) := by
    simpa using ((continuous_id.sub continuous_const).tendsto x
      (f:=fun y : E ↦ y-x)).mono_left (nhdsWithin_le_nhds (s:=S))
  filter_upwards [hm,ht.eventually (line_remainder h hd)] with y hy hy'
  rw [add_sub_cancel] at hy'
  change f x ≤ f y at hy
  linarith [(abs_le.mp hy').2,mul_le_mul_of_nonneg_left (hc (y-x)) hd.le]

end Sums

end RobustWave
