module

public import Solution.HeightBand

/-! The side weight uses the square of the reciprocal height. This power already gives a linear gain in the band number on the time cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

namespace Region
variable {P : Region d} {x y z : Flat d} {J K t : ℝ}
def slope (P : Region d) := P.a * P.α * P.τ^2 / (16*P.bulk^2)
theorem slope_pos (P : Region d) : 0 < P.slope :=
  div_pos (mul_pos (mul_pos P.margin P.gain) (sq_pos_of_pos P.short_pos))
    (mul_pos (by norm_num) (sq_pos_of_pos P.bulk_pos))

theorem m_sub (hy : 0 < P.h y) (hz : 0 < P.h z) :
    (P.m y-P.m z) * (P.h y*P.h z) = P.a * (P.h z-P.h y) := by
  unfold m; field_simp; ring

namespace band
variable (hz : P.band J z)
include hz

theorem score_pair {u w : Flat d} (he : (u=y ∧ w=z) ∨ (u=z ∧ w=y))
    (hc : dist y z ≤ 2*(P.τ/J))
    (hK : 0 < K) (ht : 0 < t)
    (hf : 600*P.L*t*J^3 ≤ P.a*K)
    (hl : P.h w - P.h u ≤ P.L*(50/K)) :
    t*(P.m u^2 - P.m w^2) ≤ 1 := by
  have ⟨hy,_,hu⟩ := hz.comparable hc
  have hj := hz.pos
  have ha := P.margin
  have hlo : P.a ≤ 2*J*P.h y := by
    linarith [hz.low,mul_le_mul_of_nonneg_left (hz.close hc).1 hj.le]
  have h₀ : P.a*P.a ≤ (2*J*P.h y)*(J*P.h z) :=
    mul_le_mul hlo hz.low ha.le (ha.le.trans hlo)
  have hd : P.m u-P.m w ≤ 1/(6*t*J) := by
    apply le_of_mul_le_mul_right _ (mul_pos hy hz.1.2)
    rw [show (P.m u - P.m w) * (P.h y * P.h z) = P.a * (P.h w - P.h u) by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact m_sub hy hz.1.2
      · rw [mul_comm (P.h w)]; exact m_sub hz.1.2 hy]
    apply le_trans (mul_le_mul_of_nonneg_left hl ha.le)
    apply le_of_mul_le_mul_left _ hj
    field_simp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
    linarith only [mul_le_mul_of_nonneg_right hf ha.le,mul_le_mul_of_nonneg_right h₀ hK.le]
  rw [sq_sub_sq]
  have hh : P.m y+P.m z ≤ 6*J := by linarith [hz.2.1,hz.2.2.2]
  have hp : 0 ≤ P.m y+P.m z := by linarith [m_gt hy,m_gt hz.1.2]
  rw [mul_comm (P.m u + P.m w),show P.m u + P.m w = P.m y + P.m z by
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hd hh hp (by positivity)) ht.le).trans
  field_simp; exact le_rfl

theorem gain_score (hc : dist y z ≤ 2*(P.τ/J))
    (hl : P.α * P.τ^2 / 8 ≤ J^2 * (P.h y-P.h z)) :
    P.slope * J ≤ P.m z^2 - P.m y^2 := by
  have hy := (hz.comparable hc).1
  have hj := hz.pos
  have ha := P.margin
  have hu : J*P.h y ≤ 2*P.bulk := by
    linarith [hz.high,mul_le_mul_of_nonneg_left (hz.close hc).2 hj.le]
  have hb := P.bulk_pos
  have hd : P.slope ≤ P.m z-P.m y := by
    apply le_of_mul_le_mul_right _ (mul_pos hz.1.2 hy)
    rw [m_sub hz.1.2 hy]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
    have hh := mul_le_mul hz.high hu (mul_nonneg hj.le hy.le) hb.le
    calc
      _ = P.slope*((J*P.h z)*(J*P.h y)) := by ring
      _ ≤ P.slope*(P.bulk*(2*P.bulk)) := mul_le_mul_of_nonneg_left hh P.slope_pos.le
      _ = P.a*(P.α*P.τ^2/8) := by unfold slope; field_simp; ring
      _ ≤ P.a*(J^2*(P.h y-P.h z)) := mul_le_mul_of_nonneg_left hl ha.le
      _ = _ := by ring
  rw [sq_sub_sq,mul_comm (P.m z+P.m y)]
  exact mul_le_mul hd (by linarith [hz.2.2.1,m_gt hy]) hj.le (P.slope_pos.le.trans hd)

end band

end Region

end StarFront

end RobustWave
