module

public import Solution.RotationContact
public import Mathlib.Analysis.Normed.Module.Convex

/-! The radial windows are admissible and are separated from the whole projected rotating obstruction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric

variable {a b t r : ℝ} {e x : Vec 2}

/-- The exact radial window lies in the class of the theorem, also for r = a. -/
theorem tube_mem_windows (ha : a ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (he : ‖e‖ = 1) :
    tube a r e ∈ windows a := by
  let D := LinearMap.toSpanSingleton ℝ (Vec 2) e '' Icc (a/2) 1
  have hD : Convex ℝ D := (convex_Icc _ _).linear_image _
  have h : tube a r e = disk.D ∩ (ball 0 a ∪ thickening r D) := by
    unfold tube
    congr 2
    ext x
    simp only [mem_ofPred_eq,mem_thickening_iff,D,exists_mem_image,LinearMap.toSpanSingleton_apply]
  have hb : ball (0:Vec 2) a ⊆ disk.D := fun x hx ↦ mem_disk.mpr
    ((show ‖x‖ < a by simpa [mem_ball] using hx).trans ha.2).le
  have hs : ∀ s ∈ Icc (a/2) 1, s • e ∈ thickening r D := by
    intro s hs
    exact mem_thickening_iff.mpr ⟨s • e,mem_image_of_mem _ hs,by simpa using hr⟩
  have hae : a/2 ≤ 1 := by linarith [ha.2]
  have hc : (a/2) • e ∈ ball 0 a := by
    rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_of_nonneg (by linarith [ha.1])]
    linarith [ha.1]
  have hd := hb hc
  have hd' := hs _ (left_mem_Icc.mpr hae)
  have hw : e ∈ thickening r D := by simpa using hs _ (right_mem_Icc.mpr hae)
  rw [h]
  refine ⟨⟨_,isOpen_ball.union isOpen_thickening,rfl⟩,?_,
    ⟨e,⟨mem_disk.mpr he.le,Or.inr hw⟩,by simpa [mem_sphere] using he⟩,?_⟩
  · rw [inter_union_distrib_left]
    exact IsConnected.union ⟨_,⟨hd,hc⟩,hd,hd'⟩
      ((disk_convex.inter (convex_ball _ _)).isConnected ⟨_,hd,hc⟩)
      ((disk_convex.inter (hD.thickening r)).isConnected ⟨_,hd,hd'⟩)
  · exact fun x hx ↦ subset_convexHull ℝ _ ⟨hb hx,Or.inl hx⟩

namespace Rotating

theorem time_angle (ha : a ∈ Ioo (0:ℝ) (1/100)) (ht : t ∈ J b)
    (hb : fullTime b ≤ Real.pi / rate a) : 0 ≤ Real.cos (rate a*t) := by
  have hl := (small_bounds ha).2.2.2.2.1
  have h := (le_div_iff₀ hl).mp hb
  unfold fullTime at h
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [mul_le_mul_of_nonneg_left ht.1 hl.le]
  · linarith [mul_le_mul_of_nonneg_left ht.2 hl.le]

theorem tube_projection (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hr : r ≤ a) (ht : t ∈ J b) (hb : fullTime b ≤ Real.pi / rate a)
    (hx : x ∈ closure (tube a r e)) : Z e a t x ≤ a := by
  have hf : Continuous (Z e a t) := continuous_const.inner continuous_id
  apply closure_minimal (t := {x | Z e a t x ≤ a}) _ (isClosed_le hf continuous_const) hx
  rintro y ⟨_,hy|⟨s,hs,hy⟩⟩
  · have h := (abs_le.mp (abs_real_inner_le_norm (normal e a t) y)).2
    rw [normal_unit he, one_mul] at h
    exact h.trans (show ‖y‖ < a by simpa [mem_ball] using hy).le
  · have hn : ⟪normal e a t,e⟫ = -Real.cos (rate a*t) := by
      have hq := quarter_inner (-e)
      rw [inner_neg_right,neg_eq_zero] at hq
      simp [normal,inner_add_left,real_inner_smul_left,hq,he]
    have h1 := (abs_le.mp (abs_real_inner_le_norm (normal e a t) (y-s • e))).2
    rw [normal_unit he,one_mul,inner_sub_right,real_inner_smul_right,hn,← dist_eq_norm] at h1
    have h2 := mul_nonneg (show 0 ≤ s by linarith [ha.1,hs.1]) (time_angle ha ht hb)
    change ⟪normal e a t,y⟫ ≤ a
    linarith

theorem region_separated (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hr : r ≤ a) (hb : fullTime b ≤ Real.pi / rate a) :
    Prod.snd '' region e a b ⊆ disk.D \ closure (tube a r e) := by
  rintro _ ⟨⟨t,x⟩,⟨⟨ht,hx⟩,hp⟩,rfl⟩
  refine ⟨hx,fun h ↦ ?_⟩
  have hz := tube_projection ha he hr ht hb (x := x) h
  obtain ⟨hc,_,hq,_⟩ := small_bounds ha
  change 0 ≤ Z e a t x - cut a - bend a * Y e a t x ^ 2 at hp
  linarith [mul_nonneg hq.le (sq_nonneg (Y e a t x))]

end Rotating

end RobustWave
