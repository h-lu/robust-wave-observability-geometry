module

public import Solution.CentralAngle
public import Solution.DiskNecessary
public import Solution.DiskLower

/-! The exact geometric finite-time criterion and the two-sided additive estimate of Theorem 13.1. -/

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
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}

def delayLimit := baseGap + Real.log 4096
def halfError := 150 + 2/κ + delayLimit
def timeError := 2 * halfError

theorem timeError_ge : 5*π ≤ timeError := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ 4096 by norm_num)
  unfold timeError halfError delayLimit
  linarith [Real.pi_lt_four,baseGap_ge,div_pos (by norm_num : (0:ℝ) < 2) κpos]

theorem timeError_pos : 0 < timeError := (by linarith [Real.pi_pos] : 0 < 5*π).trans_le timeError_ge

theorem Frame.width_charge : P.delay ≤ P.h/a/4096 + delayLimit := by
  have h₀ := div_pos P.hpos P.apos
  have h := Real.log_le_sub_one_of_pos (div_pos h₀ (by norm_num : (0:ℝ) < 4096))
  rw [Real.log_div h₀.ne' (by norm_num)] at h
  unfold delay delayLimit
  linarith

theorem Frame.trimmed_time (D : Contact W b F) (ha : a ≤ 1/1000)
    (hgap : d + P.delay ≤ b) :
    d ≤ (π/2 - P.h/4096)/a + (150 + 2/κ) := by
  have hp := P.apos
  by_cases hd : 1/a ≤ d
  · have L : Long P b d := ⟨ha,hd,hgap⟩
    have he := P.center_sweep D L
    unfold DiskUpper.scale at he
    let u := a*(d-100-2/κ)
    have h₁ : u*(1-8*a) ≤ π/2 - P.h/4096 + 2*a := by unfold u; linarith
    have h₂ : u ≤ 6 := by
      by_contra! hn
      have hh := mul_le_mul (show (6:ℝ) ≤ u by linarith)
        (show 1/2 ≤ 1-8*a by linarith) (by norm_num : (0:ℝ) ≤ 1/2) (by linarith)
      linarith [Real.pi_lt_four,P.hpos]
    rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hp.le
    unfold u at h₃
    linarith
  · have hh : 1/a ≤ (π/2 - P.h/4096)/a :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three,P.hle]) hp.le
    linarith [div_pos (by norm_num : (0:ℝ) < 2) κpos]

include P in
theorem Frame.time (D : Contact W b F) (ha : a ≤ 1/1000) :
    b ≤ (π/a + timeError)/2 := by
  have h₁ := P.trimmed_time (d := b-P.delay) D ha (by linarith)
  have h₂ := P.width_charge
  rw [sub_div,div_right_comm π,div_right_comm P.h] at h₁
  unfold timeError halfError
  linarith

theorem beta_bound (hw : W ∈ windows a) (ha : a ∈ Ioo (0:ℝ) (1/1000)) :
    beta disk W ≤ ENNReal.ofReal ((π/a + timeError)/2) := by
  obtain ⟨P⟩ := exists_frame hw ha.1
  apply beta_le_of_static
  intro b _ hb
  by_contra hn
  obtain ⟨F,D⟩ := contact_of_failure hw.1 hn
  exact hb.not_ge (P.time D ha.2.le)

theorem worst_beta_upper (ha : a ∈ Ioo (0:ℝ) (1/1000)) :
    sSup ((fun W ↦ fullTime (beta disk W)) '' windows a) ≤ ENNReal.ofReal (π/a + timeError) := by
  apply sSup_le
  rintro t ⟨W,hw,rfl⟩
  apply (mul_le_mul_right (beta_bound hw ha) (2:ℝ≥0∞)).trans_eq
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem sharp_beta (ha : a ∈ Ioo (0:ℝ) (1/1000)) :
    WithinTime a timeError (sSup ((fun W ↦ fullTime (beta disk W)) '' windows a)) :=
  ⟨(ENNReal.ofReal_le_ofReal (sub_le_sub_left timeError_ge _)).trans
    (worst_beta_lower ⟨ha.1,by linarith [ha.2]⟩),worst_beta_upper ha⟩

theorem disk_finite_iff (hw : RelOpen disk.D W) (hc : IsPreconnected W) :
    beta disk W < ⊤ ↔ (W ∩ sphere 0 1).Nonempty ∧ (0 : Vec 2) ∈ interior (convexHull ℝ W) := by
  refine ⟨disk_necessary hw,?_⟩
  rintro ⟨hh,h⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let a := min r (1/2000)
  have ha : a ∈ Ioo (0:ℝ) (1/1000) :=
    ⟨lt_min hr (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
  have hW : W ∈ windows a :=
    ⟨hw,⟨hh.mono inter_subset_left,hc⟩,hh,(ball_subset_ball (min_le_left _ _)).trans hb⟩
  exact (beta_bound hW ha).trans_lt ENNReal.ofReal_lt_top


end DiskUpper

end RobustWave
