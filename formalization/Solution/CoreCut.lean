module

public import Solution.WaveRates

/-! Support and constant regions of the cutoff on the central wave. Its envelope gives a positive comparison value on the inner ball. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

theorem shell_norm (P : Region d) (z : Flat d) :
    ‖P.r⁻¹ • (z.2-P.p)‖ = ‖z.2-P.p‖/P.r := by
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos P.radius,div_eq_inv_mul]

theorem shell_in (h : ‖z.2-P.p‖ < P.r/2) : shell P =ᶠ[𝓝 z] (1 : Flat d → ℝ) := by
  have hc : Continuous (fun z : Flat d ↦ ‖z.2-P.p‖) := (continuous_snd.sub continuous_const).norm
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
  apply bump_in
  rw [shell_norm,div_le_iff₀ P.radius]
  linarith only [hy]

theorem shell_out (h : ¬P.coreSet z) : shell P =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  have hc : Continuous (fun z : Flat d ↦ ‖z.2-P.p‖) := (continuous_snd.sub continuous_const).norm
  have ht : P.r < ‖z.2-P.p‖ := not_le.mp h
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt ht] with y hy
  apply bump_out
  rw [shell_norm,one_le_div P.radius]
  exact hy.le

theorem inner_out (h : ¬P.coreSet z) : Q.inner =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  filter_upwards [shell_out h] with y hy
  simp [inner,hy]

theorem base_out (h : ¬P.coreSet z) : Q.base =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  filter_upwards [shell_out h] with y hy
  simp [base,hy]

theorem inner_in (h : ‖z.2-P.p‖ < P.r/2) : Q.inner =ᶠ[𝓝 z] Q.core := by
  filter_upwards [shell_in h] with y hy
  simp [inner,hy]

theorem base_in (h : ‖z.2-P.p‖ < P.r/2) : Q.base =ᶠ[𝓝 z] Q.env := by
  filter_upwards [shell_in h] with y hy
  simp [base,hy]

theorem H_ge_base (z : Flat d) : Q.base z ≤ Q.H z :=
  le_add_of_nonneg_right (Q.pool_nonneg z)

theorem H_ge_pool (z : Flat d) : Q.pool z ≤ Q.H z :=
  le_add_of_nonneg_left (Q.base_nonneg z)

theorem H_ge_env (h : ‖z.2-P.p‖ < P.r/2) : Q.env z ≤ Q.H z :=
  (Q.base_in h).eq_of_nhds.symm.le.trans (Q.H_ge_base z)

theorem H_pos (hz : P.Active z) : 0 < Q.H z := by
  rcases lt_or_ge ‖z.2-P.p‖ (P.r/2) with h|h
  · exact (Q.env_pos _).trans_le (Q.H_ge_env h)
  obtain ⟨_,hs,hn⟩ := Q.local_hit hz (by linarith [P.radius])
  exact ((Q.side_pos _).trans_le (Q.covered hs hn)).trans_le (Q.H_ge_pool _)

theorem trial_zero (u : Coeff P) (hz : P.h z ≤ 0) : Q.trial u z = 0 := by
  have h : ¬ P.coreSet z := fun hh ↦ hz.not_gt (P.margin.trans (P.core z hh))
  rw [trial,Pi.add_apply,(Q.inner_out h).eq_of_nhds,Pi.zero_apply,zero_add,waves]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have ht : ¬ S.tube Q z := fun hu ↦ hz.not_gt hu.bounds.1
  rw [block,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [(Station.column_off ht j).eq_of_nhds]

end Batch

end Packet

end RobustWave
