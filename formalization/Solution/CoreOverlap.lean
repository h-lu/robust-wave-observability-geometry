module

public import Solution.CoreCut

/-! Two quantitative overlap estimates. Near the center the extra waves are exponentially small. At the radial cutoff it is the central kernel that is exponentially small. -/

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

theorem center (hz : P.Active z) (he : ‖z.2-P.p‖ ≤ P.r/100) :
    Q.side z ≤ exp (-(1/2)*Q.l) * Q.env z := by
  have h₁ := (Q.patch hz).width_bounds.2
  have hh : Q.N * Kernel.width P.p Q.T z ≤ Q.l/10 := by
    have h₂ := (le_div_iff₀ Q.Tpos).mp h₁
    have h₃ := h₂.trans (pow_le_pow_left₀ (norm_nonneg _) he 2)
    apply le_of_mul_le_mul_right _ Q.Tpos
    linarith only [mul_le_mul_of_nonneg_left h₃ Q.Npos.le,Q.link]
  rw [side,env,Kernel.envelope,←exp_add,exp_le_exp]
  have h₄ : 1 ≤ P.m z^2 := one_le_pow₀ (Region.m_gt hz.2).le
  linarith only [hh,Q.lpos,mul_le_mul_of_nonneg_left h₄ Q.lpos.le]

theorem transition (hz : P.Active z) (he : P.r/2 ≤ ‖z.2-P.p‖) (hc : P.coreSet z) :
    Q.env z ≤ exp (-1*Q.l) * Q.side z := by
  have h₁ := (Q.patch hz).width_bounds.1
  have hh : 40*Q.l ≤ Q.N * Kernel.width P.p Q.T z := by
    have h₂ := (div_le_iff₀ (mul_pos (by norm_num) Q.Tpos)).mp h₁
    have h₃ := (pow_le_pow_left₀ (half_pos P.radius).le he 2).trans h₂
    apply le_of_mul_le_mul_right _ Q.Tpos
    linarith only [mul_le_mul_of_nonneg_left h₃ Q.Npos.le,Q.link,mul_pos Q.Tpos Q.lpos]
  rw [side,env,Kernel.envelope,←exp_add,exp_le_exp]
  have h₄ := pow_le_pow_left₀ (zero_lt_one.trans (Region.m_gt hz.2)).le (Region.core_m hc) 2
  linarith only [hh,Q.lpos,mul_le_mul_of_nonneg_left h₄ Q.lpos.le]

theorem side_H (hz : P.Active z) : Q.side z ≤ exp 1 * Q.H z := by
  rcases le_total ‖z.2-P.p‖ (P.r/100) with he|he
  · apply (Q.center hz he).trans
    exact mul_le_mul (exp_le_exp.mpr (by linarith [Q.lpos]))
      (Q.H_ge_env (by linarith [P.radius])) (Q.env_pos _).le (exp_pos _).le
  · exact (Q.side_le hz he).trans (mul_le_mul_of_nonneg_left (Q.H_ge_pool _) (exp_pos _).le)

theorem env_H (hz : P.Active z) (hc : P.coreSet z) : Q.env z ≤ exp 1 * Q.H z := by
  rcases lt_or_ge ‖z.2-P.p‖ (P.r/2) with he|he
  · exact (Q.H_ge_env he).trans (le_mul_of_one_le_left (Q.H_pos hz).le (one_le_exp_iff.mpr zero_le_one))
  · exact (Q.transition hz he hc).trans ((mul_le_of_le_one_left (Q.side_pos _).le
      (exp_le_one_iff.mpr (by linarith [Q.lpos]))).trans (Q.side_H hz))

theorem rate (Q : Batch P) : 1000*Q.l ≤ Q.N * P.r^2 := by
  rw [Q.link]
  have h : 1 ≤ Q.T := P.large.trans (by
    have hu : 1 ≤ cosh 1 := one_le_cosh _
    have hd : 1 ≤ 256*((d:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    exact (le_mul_of_one_le_left (zero_le_one.trans P.large)
      (one_le_mul_of_one_le_of_one_le hd hu)).trans Q.far)
  linarith only [mul_le_mul_of_nonneg_right h Q.lpos.le]

end Batch

end Packet

end RobustWave
