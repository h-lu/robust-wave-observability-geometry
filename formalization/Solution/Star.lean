module

public import Solution.Witness
public import Solution.Exterior

/-! The balanced light star of Section 12.3 as a genuine Definition 2.1 witness, including the vertex. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {d : ℕ} {Ω K : Set (Vec d)} {p v : Vec d} {b t : ℝ}

def lightStar (K : Set (Vec d)) (p : Vec d) (b : ℝ) :=
  (fun z : ℝ × Vec d ↦ (z.1,p + |z.1| • z.2)) '' (J b ×ˢ contacts K p)

theorem lightStar_mem (hv : v ∈ contacts K p) (ht : t ∈ J b) :
    (t,p+|t| • v) ∈ lightStar K p b := ⟨(t,v),⟨ht,hv⟩,rfl⟩

theorem lightStar_compact (hK : IsCompact K) (p : Vec d) (b : ℝ) :
    IsCompact (lightStar K p b) :=
  (isCompact_Icc.prod (contacts_compact hK p)).image (by fun_prop)

theorem lightStar_subset (hcv : Convex ℝ K) (hp : p ∈ K)
    (hb : 0 < b) (hr : b ≤ radius K) :
    lightStar K p b ⊆ J b ×ˢ K := by
  rintro _ ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩
  exact ⟨ht,contact_segment hcv hp hv (hb.trans_le hr) ⟨abs_nonneg _,(abs_le.mpr ht).trans hr⟩⟩

theorem star_vertex_test (hK : IsCompact K) (hne : K.Nonempty)
    (hp : K ⊆ closedBall p (radius K)) (hr : 0 < radius K) (hb : 0 < b)
    {S : ℝ × Vec d → ℝ} (hd : ContDiffAt ℝ 2 S (0,p))
    (hm : IsLocalMaxOn S (lightStar K p b) (0,p)) : TangentTest (flat Ω) S (0,p) := by
  let l := (fderiv ℝ S (0,p)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))
  obtain ⟨v,hv,hv'⟩ := contact_direction hK hne hp hr l
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  have hplus : ∀ᶠ s in 𝓝[>] (0:ℝ),
      ((0:ℝ),p) + s • ((1:ℝ),v) ∈ lightStar K p b := by
    filter_upwards [hs] with s h
    simpa [abs_of_pos h.1] using
      lightStar_mem hv (show s ∈ J b from ⟨by linarith [h.1],h.2.le⟩)
  have hminus : ∀ᶠ s in 𝓝[>] (0:ℝ),
      ((0:ℝ),p) + s • ((-1:ℝ),v) ∈ lightStar K p b := by
    filter_upwards [hs] with s h
    simpa [abs_of_pos h.1] using
      lightStar_mem hv (show -s ∈ J b from ⟨neg_le_neg h.2.le,by linarith [h.1]⟩)
  have h1 := one_sided_max hm hd hplus
  have h2 := (one_sided_max hm hd hminus).1
  change 0 ≤ fderiv ℝ S (0,p) (0,v) at hv'
  have he : ((1:ℝ),v) + ((-1:ℝ),v) = ((0:ℝ),v) + ((0:ℝ),v) := by simp
  have h := congrArg (fderiv ℝ S (0,p)) he
  rw [map_add,map_add] at h
  have heq : fderiv ℝ S (0,p) (1,v) = 0 := by linarith [h1.1]
  exact tangentTest_flat.mpr ⟨v,hv.1,heq,h1.2 heq⟩

theorem star_branch {S : ℝ × Vec d → ℝ} (hv : v ∈ contacts K p)
    (ht : t ∈ Ioo (-b) b) (hn : t ≠ 0)
    (hd : ContDiffAt ℝ 2 S (t,p+|t| • v))
    (hm : IsLocalMaxOn S (lightStar K p b) (t,p+|t| • v)) :
    TangentTest (flat Ω) S (t,p+|t| • v) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ t+s) 0 := by fun_prop
  rcases hn.lt_or_gt with hn | hn
  · apply tangentTest_of_line hm hd (v := -v) (by rw [norm_neg];exact hv.1)
    have hs : ∀ᶠ s in 𝓝 (0:ℝ), t+s < 0 := hcont.eventually (gt_mem_nhds (by simpa using hn))
    filter_upwards [hs,time_shift ht] with s hs htime
    simpa [abs_of_neg hn,abs_of_neg hs,add_smul,add_assoc,add_comm (-(s • v))] using lightStar_mem hv htime
  · apply tangentTest_of_line hm hd hv.1
    have hs : ∀ᶠ s in 𝓝 (0:ℝ), 0 < t+s := hcont.eventually (lt_mem_nhds (by simpa using hn))
    filter_upwards [hs,time_shift ht] with s hs htime
    simpa [abs_of_pos hn,abs_of_pos hs,add_smul,add_assoc] using lightStar_mem hv htime

theorem lightStar_witness (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (hp : K ⊆ closedBall p (radius K)) (hb : 0 < b) (hr : b ≤ radius K)
    (E : Set (ℝ × Vec d)) :
    Witness (flat Ω) b (J b ×ˢ K) E (lightStar K p b) := by
  have hpk := radius_center_mem hK hne hcv hp
  refine witness_flat (lightStar_compact hK p b).isClosed (lightStar_subset hcv hpk hb hr) ?_ ?_
  · obtain ⟨v,hv,_⟩ := contact_direction hK hne hp (hb.trans_le hr) 0
    exact ⟨_,lightStar_mem hv (show (0:ℝ) ∈ J b from ⟨neg_nonpos.mpr hb.le,hb.le⟩),rfl⟩
  · rintro _ ⟨⟨t,v⟩,⟨_,hv⟩,rfl⟩ ht S hd hm _ _
    by_cases hn : t = 0
    · subst t
      simp only [abs_zero, zero_smul, add_zero] at hd hm ⊢
      exact star_vertex_test hK hne hp (hb.trans_le hr) hb hd hm
    · exact star_branch hv ht hn hd hm

end RobustWave
