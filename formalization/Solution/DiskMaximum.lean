module

public import Solution.Maximum
public import Solution.DiskGeometry

/-! Tests on the whole wall and on a hidden diameter, proof of necessity in Theorem 13.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {W A : Set (Vec 2)} {b : ℝ}

theorem Static.disk_max (hc : Static disk b W) (hb : 0 < b)
    (ha : IsCompact A) (hne : A.Nonempty) (hh : A ⊆ disk.D \ W) :
    ∃ t ∈ Ioo (-b) b, ∃ x ∈ A, ∃ f, IsMaxOn f (J b ×ˢ A) (t,x) ∧
      ContDiffAt ℝ ∞ f (t,x) ∧ Light f (t,x) ∧
      (‖x‖ = 1 → fderiv ℝ f (t,x) (0,x) < 0) := by
  obtain ⟨y,hy⟩ := hne
  have ht : (0:ℝ) ∈ J b := ⟨by linarith,hb.le⟩
  obtain ⟨⟨t,x⟩,hz,hz',f,hf,hd,hl,ho⟩ := Certificate.flat_max hc
    (isCompact_Icc.prod ha) (Set.prod_mono Subset.rfl (hh.trans sdiff_subset))
    (Set.prod_mono Subset.rfl hh) ⟨(0,y),⟨ht,hy⟩,rfl⟩
  exact ⟨t,hz',x,hz.2,f,hf,hd,hl,fun hx ↦ out_disk hx
    (ho ⟨hz.1,hh hz.2,mem_disk_wall.mpr hx⟩)⟩

theorem circle_motion_max {t : ℝ} {x : Vec 2} {f : ℝ × Vec 2 → ℝ}
    (ht : t ∈ Ioo (-b) b) (hx : ‖x‖ = 1)
    (hm : IsMaxOn f (J b ×ˢ sphere 0 1) (t,x))
    (hf : ContDiffAt ℝ ∞ f (t,x)) (hl : Light f (t,x))
    (ho : fderiv ℝ f (t,x) (0,x) < 0) : False := by
  let y := quarter x
  have hy : ‖y‖ = 1 := (norm_quarter x).trans hx
  let c := fun s : ℝ ↦ (t+s,Real.cos s • x + Real.sin s • y)
  let v := fun s : ℝ ↦ ((1 : ℝ),-Real.sin s • x + Real.cos s • y)
  have hc : c 0 = (t,x) := by simp [c]
  have hv : v 0 = (1,y) := by simp [v]
  have ht' : IsLocalMax (f ∘ c) 0 := by
    filter_upwards [time_shift ht] with s hs
    change f (c s) ≤ f (c 0)
    rw [hc]
    apply hm
    refine ⟨hs,mem_sphere.mpr ?_⟩
    rw [dist_zero_right]
    have h : ‖(c s).2‖ ^ 2 = 1 := by
      dsimp [c]
      rw [orthonormal_norm_sq hx hy (inner_quarter x),Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (c s).2]
  have dc : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt c (v s) s := by
    exact .of_forall fun s ↦ ((hasDerivAt_id' s).const_add t).prodMk
      (((Real.hasDerivAt_cos s).smul_const x).add ((Real.hasDerivAt_sin s).smul_const y))
  have dv : HasDerivAt v ((0 : ℝ),-x) 0 := by
    simpa [v] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
      (((Real.hasDerivAt_sin (0 : ℝ)).neg.smul_const x).add
        ((Real.hasDerivAt_cos 0).smul_const y))
  have h := curve_max_test ht' (by rw [hc]; exact hf.of_le (by simp)) dc dv
  rw [hc,hv,show ((0 : ℝ),-x) = -((0 : ℝ),x) by simp, map_neg] at h
  linarith [hl y hy]

theorem Static.meets_circle (hc : Static disk b W) (hb : 0 < b) :
    (W ∩ sphere 0 1).Nonempty := by
  by_contra hn
  have hs : sphere (0 : Vec 2) 1 ⊆ disk.D \ W := by
    intro x hx
    have he : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    exact ⟨mem_disk.mpr he.le,fun hw ↦ hn ⟨x,hw,hx⟩⟩
  obtain ⟨t,ht,x,hx,f,hm,hd,hl,ho⟩ := hc.disk_max hb (isCompact_sphere _ _)
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hs
  have he : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  exact circle_motion_max ht he hm hd hl (ho he)

/-- At either end of a diameter the inward radial derivative is positive. -/
theorem radial_max_impossible {A : Set (ℝ × Vec 2)} {t : ℝ} {x : Vec 2}
    {f : ℝ × Vec 2 → ℝ} (hm : IsMaxOn f A (t,x)) (hf : ContDiffAt ℝ ∞ f (t,x))
    (ho : fderiv ℝ f (t,x) (0,x) < 0)
    (hi : ∀ᶠ s in 𝓝[>] (0 : ℝ), (t,(1-s) • x) ∈ A) : False := by
  apply inward_impossible hm hf (c := fun s ↦ (t,(1-s) • x))
    (u := ((0 : ℝ),-x)) (by simp) _ _ hi
  · simpa using (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const x)
  · rw [show ((0 : ℝ),-x) = -((0 : ℝ),x) by simp, map_neg]
    exact neg_pos.mpr ho

/-- Every diameter must meet the observation, endpoints included. -/
theorem Static.meets_kernel (hc : Static disk b W) (hb : 0 < b)
    (l : Vec 2 →L[ℝ] ℝ) {v : Vec 2} (hv : ‖v‖ = 1) (hn : l v = 0) :
    ∃ x ∈ W, l x = 0 := by
  by_contra! h
  let A := disk.D ∩ l ⁻¹' {0}
  have hA : IsCompact A := disk_isCompact.inter_right (isClosed_singleton.preimage l.continuous)
  have ha : A.Nonempty := ⟨0,mem_disk.mpr (by simp),map_zero l⟩
  have hh : A ⊆ disk.D \ W := fun _ hx ↦ ⟨hx.1,fun hw ↦ h _ hw hx.2⟩
  obtain ⟨t,ht,x,hx,f,hm,hd,hl,ho⟩ := hc.disk_max hb hA ha hh
  have hx0 : l x = 0 := hx.2
  rcases (mem_disk.mp hx.1).eq_or_lt with he | hlt
  · apply radial_max_impossible hm hd (ho he)
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    filter_upwards [hpos, (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
      with s hs hs'
    change s < 1 at hs'
    refine ⟨Ioo_subset_Icc_self ht,mem_disk.mpr ?_,?_⟩
    · rw [norm_smul,he,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hs'.le)]
      linarith
    · change l ((1-s) • x) = 0
      rw [map_smul,hx0,smul_zero]
  · apply light_line_impossible hm hd hl hv
    have he : ContinuousAt (fun s : ℝ ↦ ‖x + s • v‖) 0 := by fun_prop
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), ‖x+s • v‖ < 1 :=
      he.eventually (gt_mem_nhds (by simpa using hlt))
    filter_upwards [time_shift ht,hsmall] with s hs hs'
    refine ⟨by simpa using hs,mem_disk.mpr hs'.le,?_⟩
    change l (x+s • v) = 0
    simp [hx0,hn]

end RobustWave
