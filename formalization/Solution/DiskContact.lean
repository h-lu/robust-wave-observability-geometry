module

public import Solution.Margin
public import Solution.ConvexWall
public import Solution.DiskMaximum

/-! The canonical witness of the alternative, specialized to the disk. It admits critical tests as well. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}

theorem disk_out_of_radial (hx : ‖x‖ = 1) (hd : ContDiffAt ℝ 2 S (t,x))
    (ho : fderiv ℝ S (t,x) (0,x) < 0) : Inward disk S (t,x) := by
  have hρ := diskDef_wall hx
  apply (hρ.sign_near disk_admissible).self_of_nhds (mem_disk_wall.mpr hx) t S hd
  have hsharp : sharp disk x x (fderiv ℝ diskDef x) = (2 : ℝ) • x := by
    have ht : x ∈ (chartAt (Vec 2) x).target := mem_chart_target _ _
    apply gForm_ext disk ht
    intro w
    rw [sharp_apply disk ht, diskDef_deriv,gForm_apply,metric,gram_form]
    change _ = ⟪mfderiv (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 2)) id x
      ((NormedSpace.fromTangentSpace x).symm ((2:ℝ) • x)),
      mfderiv (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 2)) id x ((NormedSpace.fromTangentSpace x).symm w)⟫
    rw [mfderiv_id]
    exact (real_inner_smul_left x w 2).symm
  change fderiv ℝ S (t,x) (0,sharp disk x x (fderiv ℝ diskDef x)) < 0
  rw [hsharp,show ((0:ℝ),(2:ℝ) • x) = (2:ℝ) • ((0:ℝ),x) by simp,map_smul,smul_eq_mul]
  linarith

/-- Extra testing at critical points is derived for the canonical witness,
not imposed on the witnesses of Definition 2.1. -/
structure Contact (W : Set (Vec 2)) (b : ℝ) (F : Set (ℝ × Vec 2)) : Prop where
  compact : IsCompact F
  inside : F ⊆ J b ×ˢ (disk.D \ W)
  middle : ∃ z ∈ F, z.1 = 0
  test : ∀ z ∈ F, z.1 ∈ Ioo (-b) b → ∀ S : ℝ × Vec 2 → ℝ,
    ContDiffAt ℝ 2 S z → IsLocalMaxOn S F z → (‖z.2‖ = 1 → fderiv ℝ S z (0,z.2) < 0) →
    ∃ v : Vec 2, ‖v‖ = 1 ∧ fderiv ℝ S z (1,v) = 0 ∧
      fderiv ℝ (fun y ↦ fderiv ℝ S y (1,v)) z (1,v) ≤ 0

theorem contact_of_failure (hw : RelOpen disk.D W) (h : ¬ Static disk b W) :
    ∃ F, Contact W b F := by
  have D := stationary_pair (b := b) disk_admissible hw
  have hm : ∃ z ∈ nucleus disk b (J b ×ˢ (disk.D \ W))
      (J b ×ˢ ((disk.D \ W) ∩ frontier disk.D)), z.1 = 0 := by
    by_contra hn
    exact h (D.certificate_of_no_middle hn)
  have hwit := D.nucleus_witness hm
  refine ⟨_,D.compact.of_isClosed_subset hwit.closed hwit.hidden,hwit.hidden,hm,?_⟩
  intro z hz ht S hd hmax ho
  apply (tangentTest_flat (Ω := ball (0:Vec 2) 1)).mp
  apply D.nucleus_test (f := S) hz ht hd hmax
  intro he
  have hx := mem_disk_wall.mp (D.wall z he)
  exact disk_out_of_radial hx hd (ho hx)

theorem Contact.no_max (c : Contact W b F) (hz : z ∈ F) (ht : z.1 ∈ Ioo (-b) b)
    (hd : ContDiffAt ℝ 2 S z) (hm : IsLocalMaxOn S F z)
    (ho : ‖z.2‖ = 1 → fderiv ℝ S z (0,z.2) < 0) (hl : Light S z) : False := by
  obtain ⟨v,hv,_,hh⟩ := c.test z hz ht S hd hm ho
  exact (hl v hv).not_ge hh

theorem Contact.norm_le (c : Contact W b F) (hz : z ∈ F) : ‖z.2‖ ≤ 1 :=
  mem_disk.mp (c.inside hz).2.1

theorem Contact.abs_le (c : Contact W b F) (hz : z ∈ F) : |z.1| ≤ b :=
  _root_.abs_le.mpr (c.inside hz).1

end DiskUpper

end RobustWave
