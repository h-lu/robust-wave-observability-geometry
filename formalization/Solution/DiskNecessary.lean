module

public import Solution.DiskMaximum
public import Solution.Threshold
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Necessity in Theorem 13.1, including relative boundary points and the empty window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {W : Set (Vec 2)} {b : ℝ}

theorem RelOpen.disk_interior (hw : RelOpen disk.D W) (hne : W.Nonempty) :
    (interior (convexHull ℝ W)).Nonempty := by
  obtain ⟨U,hu,rfl⟩ := hw
  obtain ⟨x,hx,hxu⟩ := hne
  obtain ⟨y,hy,hyb⟩ := mem_closure_iff.mp
    (show x ∈ closure (ball 0 1) from hx) U hu hxu
  have h : ball (0 : Vec 2) 1 ∩ U ⊆ convexHull ℝ (disk.D ∩ U) :=
    (Set.inter_subset_inter (show ball (0 : Vec 2) 1 ⊆ disk.D from subset_closure)
      Subset.rfl).trans (subset_convexHull ℝ _)
  exact ⟨y,interior_maximal h (isOpen_ball.inter hu) ⟨hyb,hy⟩⟩

/-- Relative openness permits a perturbation toward any point of the disk,
even when the given member of the window is an endpoint of a diameter. -/
theorem RelOpen.disk_line {x y : Vec 2} (hw : RelOpen disk.D W)
    (hx : x ∈ W) (hy : y ∈ disk.D) :
    ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y s ∈ W := by
  obtain ⟨U,hu,rfl⟩ := hw
  have ht := (AffineMap.lineMap (k := ℝ) x y).continuous_of_finiteDimensional
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), AffineMap.lineMap x y s ∈ U :=
    ht.continuousAt.eventually (hu.mem_nhds (by simpa using hx.2))
  obtain ⟨s,hs,hs'⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs,disk_convex.lineMap_mem hx.1 hy (Ioo_subset_Icc_self hs),hs'⟩

theorem disk_functional_directions (l : Vec 2 →L[ℝ] ℝ) (hl : l ≠ 0) :
    (∃ v : Vec 2, ‖v‖ = 1 ∧ l v = 0) ∧ ∃ w ∈ disk.D, 0 < l w := by
  let u := (InnerProductSpace.toDual ℝ (Vec 2)).symm l
  have hu : u ≠ 0 := by simpa [u] using hl
  have hnorm := norm_pos_iff.mpr hu
  have he (x : Vec 2) : l x = ⟪u,x⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    simp [u]
  refine ⟨⟨‖u‖⁻¹ • quarter u,?_,?_⟩,‖u‖⁻¹ • u,mem_disk.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_quarter,inv_mul_cancel₀ hnorm.ne']
  · rw [he,real_inner_smul_right,inner_quarter,mul_zero]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hnorm.ne']
  · rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity

theorem Static.disk_center (hc : Static disk b W) (hb : 0 < b) (hw : RelOpen disk.D W) :
    (0 : Vec 2) ∈ interior (convexHull ℝ W) := by
  by_contra hn
  have hi := hw.disk_interior ((hc.meets_circle hb).mono inter_subset_left)
  obtain ⟨l,hl,hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (convex_convexHull ℝ W) hn hi
  obtain ⟨⟨v,hv,hv'⟩,w,hw',hwpos⟩ := disk_functional_directions l hl
  obtain ⟨x,hx,hx'⟩ := hc.meets_kernel hb l hv hv'
  obtain ⟨s,hs,hs'⟩ := hw.disk_line hx hw'
  have h := hsep _ (subset_convexHull ℝ W hs')
  rw [AffineMap.lineMap_apply_module,map_add,map_smul,hx',smul_zero,zero_add,
    map_smul,smul_eq_mul,map_zero] at h
  exact (mul_pos hs.1 hwpos).not_ge h

/-- The forward direction does not require connectedness. -/
theorem disk_necessary (hw : RelOpen disk.D W) (h : beta disk W < ⊤) :
    (W ∩ sphere 0 1).Nonempty ∧ (0 : Vec 2) ∈ interior (convexHull ℝ W) := by
  obtain ⟨b,hb,hc⟩ := exists_static_of_beta_finite h
  exact ⟨hc.meets_circle hb,hc.disk_center hb hw⟩

end RobustWave
