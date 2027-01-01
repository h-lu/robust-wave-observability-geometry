module

public import Solution.EdgeScale

/-! The reciprocal distance grows at most polynomially along a side test. The entire comparison weight, including all nearby stations, vanishes rapidly. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {Ω : Set (Vec d)} {Q : Batch P} {u : Coeff P}
  {v : Ultrafilter (Flat d)} {z : Flat d}

open StarFront
namespace Edge
variable (h : Edge P z v)
include h

def weight (Q : Batch P) : Weight (h.scale Q) := ⟨Q.H,h.inner.mono fun _ hi ↦ Q.H_pos hi⟩
def route (Q : Batch P) : Track d (Vec d) (h.weight Q) := ⟨id,z,tendsto_id.mono_left h.towards⟩
theorem test (Q : Batch P) : Test (h.route Q) (fun _ ↦ Q) :=
  (h.sweep Q).test (h.inner.mono fun _ hi ↦ band_in (rank_band hi))

theorem distance (Q : Batch P) : Poly (h.scale Q) (fun y ↦ ‖y-z‖⁻¹) := by
  apply ((Poly.const _ (P.L/P.a)).mul (h.test Q).m).mono
  change ∀ᶠ y in v, |‖y-z‖⁻¹| ≤ |P.L/P.a * P.m y|
  have hd : ∀ᶠ y in v, dist y z < 1 :=
    (Metric.eventually_nhds_iff.mpr ⟨1,zero_lt_one,fun _ he ↦ he⟩).filter_mono h.towards
  filter_upwards [hd,h.inner] with y hy ha
  have hh : ‖z‖ ≤ P.M+2 := by
    have he := dist_triangle z y 0
    rw [dist_zero_right,dist_zero_right,dist_comm z] at he
    linarith [ha.norm]
  have hg : P.h y ≤ P.L*dist y z := by
    linarith only [h.endpt,(le_abs_self _).trans (P.lip y (by linarith [ha.norm]) _ hh)]
  have hn : 0 < dist y z := dist_pos.mpr (by
    intro he
    have := he ▸ ha.2
    exact h.endpt.not_gt this)
  have hr := P.margin
  have hm := zero_lt_one.trans (Region.m_gt ha.2)
  rw [←dist_eq_norm,abs_of_pos (inv_pos.mpr hn)]
  apply le_trans _ (le_abs_self _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hg hm.le,Region.m_mul ha.2,ha.2]

theorem small_side (Q : Batch P) : Rapid (h.scale Q) Q.side := by
  apply ((h.sweep Q).decay 1 zero_lt_one).mono
  change ∀ᶠ y in v, |Q.side y| ≤ |exp (-1*Q.l*rankAt P y)|
  filter_upwards [h.inner] with y hy
  rw [Batch.side,abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  have hh := (rank_band hy).2.2.1.trans (le_self_pow₀ (Region.m_gt hy.2).le (by decide : 2 ≠ 0))
  linarith only [mul_le_mul_of_nonneg_left hh Q.lpos.le]

omit h in
theorem pool_bound (Q : Batch P) (y : Flat d) :
    Q.pool y ≤ ((Q.localSet y).card:ℝ)*exp 1*Q.side y := by
  rw [mul_assoc,←nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro S _
  by_cases ht : S.tube Q y
  · exact (S.cover_le Q y).trans ht.compare
  · rw [(Station.cover_off ht).eq_of_nhds,Pi.zero_apply]
    exact (mul_pos (exp_pos _) (Q.side_pos _)).le

theorem decay (Q : Batch P) : Rapid (h.scale Q) Q.H := by
  apply (((h.test Q).card.mul (Poly.const _ (exp 1))).mul_rapid (h.small_side Q)).mono
  change ∀ᶠ y in v, |Q.H y| ≤ |((Q.localSet y).card:ℝ)*exp 1*Q.side y|
  filter_upwards [h.inner,h.large.eventually (eventually_gt_atTop 2)] with y hy hh
  have he : ¬ P.coreSet y := fun he ↦ hh.not_ge (Region.core_m he)
  rw [abs_of_pos (Q.H_pos hy),Batch.H,Pi.add_apply,(Q.base_out he).eq_of_nhds,Pi.zero_apply,zero_add]
  exact (pool_bound Q y).trans (le_abs_self _)

end Edge

end Packet

end RobustWave
