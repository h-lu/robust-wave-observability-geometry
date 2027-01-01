module

public import Solution.RowBudget

/-! Verification of the compact-family hypotheses for rounded phases with prescribed ideal pairings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {U V Y Z m n t b X : ℝ}


namespace Quality
variable (H : Quality R K P c Z)
include H

theorem radial_error (he : 0 < e) (hw : |d*w| ≤ c*Z) :
    |d*w/(R*e)| ≤ c^2*Z/e := by
  have hR := H.radius
  have hC := H.nc
  have hZ := H.nz
  rw [abs_div,abs_of_pos (mul_pos hR he),show |d*w|/(R*e) = |d*w| * R⁻¹/e by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring]
  apply div_le_div_of_nonneg_right _ he.le
  exact (mul_le_mul hw H.radial (inv_pos.mpr hR).le (by positivity)).trans_eq (by ring)

theorem mem_row {i j : ℝ} (he : 0 < e) (he' : e ≤ 1) (hz : Z ≤ e)
    (hw : |d*w| ≤ c*Z) (hk : |p.k| ≤ c*K) (hk' : |q.k-p.k| ≤ c*(K*e))
    (hu : μ ≠ 0) (hm : |μ| ≤ c) (hr : |μ⁻¹| ≤ c)
    (hp : Nearby R K (budget c) Z X Y p) (hq : Nearby R K (budget c) Z U V q)
    (hg : X*X-Y*Y = μ*L.diag+i*e) (hl : U*U-V*V = μ*L.diag+j*e)
    (ht : X*U-Y*V = μ*L.cross) (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (hc : L.diag = 0 → i = -1 ∧ j = 1 ∧ Z = e^2) :
    row L R d w K e μ p q ∈ Rows L (capacity c) := by
  have h0 := H.cap
  obtain ⟨hA,hB,hC,hD⟩ := capacity_bounds h0
  have h1 := hp.offset hp H.small he hg
  have h2 := hq.offset hq H.small he hl
  have h3 := hp.offset hq (b := L.cross) (μ := μ) (u := 0) H.small he
    (by simpa only [zero_mul,add_zero] using ht)
  have h4 := H.radial_error he hw
  have hK := H.freq
  refine ⟨bound_row L (H.nc.le.trans hA) ?_ ?_ ?_ (hm.trans hA) (hr.trans hA)
    ((hp.space.size H.small).trans hB) ((hq.space.size H.small).trans hB)
    (offset_bound h1 h0 he hz hi) (offset_bound h3 h0 he hz (by norm_num))
    (offset_bound h2 h0 he hz hj) ?_,mul_inv_cancel₀ hu,fun h ↦ ?_⟩
  · rw [abs_of_pos he]
    exact he'.trans (h0.trans hA)
  · rw [abs_div,abs_of_pos hK]
    exact ((div_le_iff₀ hK).mpr hk).trans hA
  · rw [abs_div,abs_of_pos (mul_pos hK he)]
    exact ((div_le_iff₀ (mul_pos hK he)).mpr hk').trans hA
  · exact h4.trans (((div_le_iff₀ he).mpr (mul_le_mul_of_nonneg_left hz (sq_nonneg c))).trans hD)
  · obtain ⟨rfl,rfl,rfl⟩ := hc h
    have hd : 6*(budget c)^2*e^2/e ≤ capacity c*e := by
      rw [mul_div_assoc,sq e,mul_div_cancel_right₀ _ he.ne']
      exact mul_le_mul_of_nonneg_right (by linarith only [hC]) he.le
    rw [sub_neg_eq_add] at h1
    refine ⟨h1.trans hd,h2.trans hd,h4.trans ?_⟩
    change c^2*e^2/e ≤ capacity c*e
    rw [mul_div_assoc,sq e,mul_div_cancel_right₀ _ he.ne']
    exact mul_le_mul_of_nonneg_right hD he.le

end Quality

end Layers

end RobustWave
