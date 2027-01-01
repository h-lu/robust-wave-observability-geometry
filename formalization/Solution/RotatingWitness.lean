module

public import Solution.DiskLower
public import Solution.Witness

/-! The rotating cap passes the full relative C² maximum test, including contacts with the wall. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Rotating
variable {a b r : ℝ} {e : Vec 2}

theorem region_witness (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hb : 0 < b) :
    let K := Prod.snd '' region e a b
    Witness disk b (J b ×ˢ K) (J b ×ˢ (K ∩ frontier disk.D)) (region e a b) := by
  apply witness_flat (H := J b ×ˢ (Prod.snd '' region e a b)) (region_compact e a b).isClosed
    (fun _ hz ↦ ⟨hz.1.1,mem_image_of_mem _ hz⟩)
    ⟨(0,-e),region_middle he ha hb,rfl⟩
  rintro ⟨t,x⟩ hz ht S hd hm _ ho
  rcases (mem_disk.mp hz.1.2).eq_or_lt with hx | hx
  · have hw := out_disk (x := x) hx (ho ⟨hz.1.1,mem_image_of_mem _ hz,mem_disk_wall.mpr hx⟩)
    have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), (t,x) + s • ((0:ℝ),-x) ∈ region e a b := by
      filter_upwards [wall_motion he ha hz.1.1 hx hz.2] with s hs
      simpa [add_smul,sub_eq_add_neg] using hs
    have hn := (one_sided_max hm hd hi).1
    rw [show ((0:ℝ),-x) = -((0:ℝ),x) by simp, map_neg] at hn
    exact False.elim (hw.not_ge (neg_nonpos.mp hn))
  · obtain ⟨v,hv,hi⟩ := interior_motion he ha ht hx hz.2
    exact tangentTest_of_line hm hd hv hi

/-- For all widths in the theorem the compact footprint is disjoint from
the closure of the whole window. The physical wall is allowed. -/
theorem tube_witness (ha : a ∈ Ioo (0:ℝ) (1/100)) (he : ‖e‖ = 1)
    (hr : r ∈ Ioc 0 a) (hb : 0 < b) (ht : fullTime b ≤ Real.pi / rate a) :
    ∃ K ⊆ disk.D \ closure (tube a r e), IsCompact K ∧
      ∃ F, Witness disk b (J b ×ˢ K) (J b ×ˢ (K ∩ frontier disk.D)) F :=
  ⟨_,region_separated ha he hr.2 ht,(region_compact e a b).image continuous_snd,
    _,region_witness ha he hb⟩

end RobustWave
