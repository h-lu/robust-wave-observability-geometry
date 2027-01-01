module

public import Solution.RotationDerivative

/-! Local inward and light paths for the rotating obstruction, Section 13.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rotating

variable {a b t : ℝ} {e x : Vec 2}

def region (e : Vec 2) (a b : ℝ) :=
  (J b ×ˢ disk.D) ∩ {p | 0 ≤ level e a p}

theorem region_compact (e : Vec 2) (a b : ℝ) : IsCompact (region e a b) :=
  (isCompact_Icc.prod disk_isCompact).inter_right
    (isClosed_le continuous_const (level_continuous e a))

theorem region_middle (he : ‖e‖ = 1) (ha : a ∈ Ioo (0:ℝ) (1/100))
    (hb : 0 < b) : ((0:ℝ),-e) ∈ region e a b := by
  refine ⟨⟨⟨by linarith,hb.le⟩,mem_disk.mpr (by simp [he])⟩,?_⟩
  change 0 ≤ level e a (0,-e)
  have hq : ⟪quarter (-e),e⟫ = 0 := by
    have h := quarter_inner (-e)
    rwa [inner_neg_right,neg_eq_zero] at h
  simp [level,Z,Y,tangent,normal_zero,he,hq]
  linarith [(small_bounds ha).2.1,ha.2]

theorem frame_disk (he : ‖e‖ = 1) (hx : x ∈ disk.D) (a t : ℝ) :
    Z e a t x ^ 2 + Y e a t x ^ 2 ≤ 1 := by
  rw [frame_sq he]
  simpa using pow_le_pow_left₀ (norm_nonneg _) (mem_disk.mp hx) 2

theorem contact_vector (he : ‖e‖ = 1) (ha : a ∈ Ioo (0:ℝ) (1/100))
    (hx : x ∈ disk.D) (hc : level e a (t,x) = 0) :
    ∃ v : Vec 2, ‖v‖ = 1 ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ level e a (t+s,x+s • v) := by
  have hd := frame_disk he hx a t
  obtain ⟨z,y,hzy,hy,hy',ht⟩ := tangent_exists ha hd hc
  let v := z • normal e a t + y • tangent e a t
  have hn := normal_unit he a t
  have hm := tangent_unit he a t
  have hnm : ⟪normal e a t,tangent e a t⟫ = 0 := inner_quarter _
  have hmn : ⟪tangent e a t,normal e a t⟫ = 0 := quarter_inner _
  have hzv : Z e a t v = z := by
    simp [Z,v,inner_add_right,real_inner_smul_right,hn,hnm]
  have hyv : Y e a t v = y := by
    simp [Y,v,inner_add_right,real_inner_smul_right,hm,hmn]
  have hv : ‖v‖ = 1 := by
    have hs : ‖v‖^2 = 1 := (orthonormal_norm_sq hn hm hnm z y).trans hzy
    nlinarith [norm_nonneg v]
  have hv' : variation e a (t+0) (x+(0:ℝ) • v) v = 0 := by
    simpa [variation,hzv,hyv] using ht
  have h2 := light_deriv_two e a t x v
  rw [hzv,hyv] at h2
  have hh := rises_both (light_deriv e a t x v) h2
    (tangent_acceleration ha hd hc hy hy' ht) hv'
  exact ⟨v,hv,by simpa [hc] using hh⟩

theorem interior_motion (he : ‖e‖ = 1) (ha : a ∈ Ioo (0:ℝ) (1/100))
    (ht : t ∈ Ioo (-b) b) (hx : ‖x‖ < 1) (hc : 0 ≤ level e a (t,x)) :
    ∃ v : Vec 2, ‖v‖ = 1 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), (t,x) + s • ((1:ℝ),v) ∈ region e a b := by
  have h : ∃ v : Vec 2, ‖v‖ = 1 ∧ ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ level e a (t+s,x+s • v) := by
    rcases hc.eq_or_lt with h0 | hpos
    · exact contact_vector he ha (mem_disk.mpr hx.le) h0.symm
    · have hf := (light_deriv e a t x e 0).continuousAt
      have hp : 0 < level e a (t+0,x+(0:ℝ) • e) := by simpa using hpos
      exact ⟨e,he,(hf.eventually (lt_mem_nhds hp)).mono fun _ h' ↦ le_of_lt h'⟩
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨v,hv,?_⟩
  have hs := (linear_path_deriv x v 0).continuousAt.norm
  have h1 : ∀ᶠ s in 𝓝 (0:ℝ), ‖x + s • v‖ < 1 := hs.eventually (gt_mem_nhds (by simpa using hx))
  filter_upwards [time_shift ht,h1,hv'] with s hs h1 hh
  rw [show (t,x) + s • ((1:ℝ),v) = (t+s,x+s • v) by simp]
  exact ⟨⟨hs,mem_disk.mpr h1.le⟩,hh⟩

theorem wall_motion (he : ‖e‖ = 1) (ha : a ∈ Ioo (0:ℝ) (1/100))
    (ht : t ∈ J b) (hx : ‖x‖ = 1) (hc : 0 ≤ level e a (t,x)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (t,(1-s) • x) ∈ region e a b := by
  have hf := inward_deriv e a t x
  have h0 : level e a (t,((1:ℝ)-0) • x) = level e a (t,x) := by simp
  have h : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ level e a (t,(1-s) • x) := by
    rcases hc.eq_or_lt with hz | hp
    · have hd := frame_sq he a t x
      rw [hx,one_pow] at hd
      have hh := increases_right hf (wall_contact ha hd hz.symm)
      exact hh.mono fun _ h' ↦ (hz.trans h0.symm).le.trans h'.le
    · have hh := hf.continuousAt.eventually (lt_mem_nhds (hp.trans_eq h0.symm))
      exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ h' ↦ le_of_lt h'
  filter_upwards [h,Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs hs'
  refine ⟨⟨ht,mem_disk.mpr ?_⟩,hs⟩
  rw [norm_smul,hx,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hs'.2.le)]
  linarith [hs'.1]

end Rotating

end RobustWave
