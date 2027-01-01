module

public import Solution.Tube

/-! The rotating obstruction and the lower half of the sharp worst certificate time in Theorem 13.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric Rotating
variable {W : Set (Vec 2)} {e : Vec 2} {a b r : ℝ}

/-- At a maximum over the rotating cap either an inward path enters the cap
at the wall, or a straight light line is available on both sides. -/
theorem rotating_no_static (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hb : 0 < b) (hh : Prod.snd '' region e a b ⊆ disk.D \ W) :
    ¬Static disk b W := by
  intro hc
  obtain ⟨⟨t,x⟩,hz,ht,f,hm,hd,hl,ho⟩ := Certificate.flat_max hc (region_compact e a b)
    (fun _ h ↦ h.1) (fun _ h ↦ ⟨h.1.1,hh (mem_image_of_mem _ h)⟩)
    ⟨(0,-e),region_middle he ha hb,rfl⟩
  have hx : x ∈ disk.D := hz.1.2
  rcases (mem_disk.mp hx).eq_or_lt with hx | hx
  · have hw : x ∈ frontier disk.D := mem_disk_wall.mpr hx
    have hn := out_disk hx (ho ⟨hz.1.1,hh (mem_image_of_mem _ hz),hw⟩)
    exact radial_max_impossible hm hd hn (wall_motion he ha hz.1.1 hx hz.2)
  · obtain ⟨v,hv,hv'⟩ := interior_motion he ha ht hx hz.2
    exact light_line_impossible hm hd hl hv hv'

theorem tube_no_static (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hr : r ≤ a) (hb : 0 < b) (ht : fullTime b ≤ Real.pi / rate a) :
    ¬Static disk b (tube a r e) := by
  apply rotating_no_static ha he hb
  intro x hx
  have hh := region_separated ha he hr ht hx
  exact ⟨hh.1,fun h ↦ hh.2 (subset_closure h)⟩

theorem rotation_time_bound (ha : 0 < a) : Real.pi / a - 5*Real.pi ≤ Real.pi / rate a := by
  have hr : 0 < rate a := by unfold rate; positivity
  rw [le_div_iff₀ hr]
  unfold rate
  field_simp
  nlinarith [sq_nonneg a]

theorem tube_beta_bound (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hr : r ≤ a) : ENNReal.ofReal (Real.pi / rate a) ≤ fullTime (beta disk (tube a r e)) := by
  let b := Real.pi / rate a / 2
  have hb := div_pos (div_pos Real.pi_pos (small_bounds ha).2.2.2.2.1)
    (by norm_num : (0:ℝ) < 2)
  have ht : fullTime b = Real.pi / rate a := by unfold fullTime b; ring
  have h := beta_ge_of_not_static hb (tube_no_static ha he hr hb ht.le)
  calc
    _ = ENNReal.ofReal (fullTime b) := congrArg _ ht.symm
    _ = (2 : ℝ≥0∞) * ENNReal.ofReal b := by
      rw [fullTime, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := mul_le_mul_right h _

/-- Absolute additive loss 5π, independent of the direction and tube width. -/
theorem worst_beta_lower (ha : a ∈ Ioo (0:ℝ) (1/100)) :
    ENNReal.ofReal (Real.pi/a - 5*Real.pi) ≤
      sSup ((fun W ↦ fullTime (beta disk W)) '' windows a) := by
  let e : Vec 2 := axis 0
  have he : ‖e‖ = 1 := by simp [e,axis]
  have h := tube_mem_windows (a := a) ⟨ha.1,by linarith [ha.2]⟩ ha.1 he
  exact (ENNReal.ofReal_le_ofReal (rotation_time_bound ha.1)).trans
    ((tube_beta_bound ha he (r := a) le_rfl).trans (le_sSup (mem_image_of_mem _ h)))

end RobustWave
