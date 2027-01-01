module

public import Solution.Station

/-! Comparison with the central null segment and its strict gain near the ends. -/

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

open StarFront
namespace Station
variable {S : Station P} {Q : Batch P}

namespace tube
variable (ht : S.tube Q z)
include ht
theorem close : dist z S.c ≤ 2*S.span := by
  have h := dist_triangle z (S.line z) S.c
  rw [S.dist_line] at h
  linarith only [h,ht.1,ht.2,S.narrow Q]

theorem bounds : 0 < P.h z ∧ S.J ≤ 2*P.m z ∧ P.m z ≤ 4*S.J :=
  S.band.comparable ht.close

theorem norm : ‖z‖ ≤ P.M+2 := by
  have h := dist_triangle z S.c 0
  rw [dist_zero_right,dist_zero_right] at h
  linarith only [h,ht.close,S.span_le,S.band.1.norm]

theorem estimate :
    P.h S.c + P.α*S.dt z^2 - P.h z ≤ P.L*(50/S.K Q) := by
  have h := S.rise (ht.1.trans S.span_time)
  have hl : ‖S.line z‖ ≤ P.M+2 := by
    have h' := dist_triangle (S.line z) S.c 0
    rw [dist_zero_right,dist_zero_right,S.dist_line] at h'
    linarith only [h',ht.1,S.span_le,S.band.1.norm]
  change _ ≤ P.h (S.line z) at h
  have hv := P.lip _ hl _ ht.norm
  rw [dist_comm] at hv
  linarith only [h,(le_abs_self _).trans hv, mul_le_mul_of_nonneg_left ht.2 P.lip_nonneg]

theorem compare : Q.side S.c ≤ exp 1 * Q.side z := by
  have hl : P.h S.c-P.h z ≤ P.L*(50/S.K Q) := by
    linarith only [ht.estimate,mul_nonneg P.gain.le (sq_nonneg (S.dt z))]
  have h := S.band.score_pair (y:=z) (Or.inl ⟨rfl,rfl⟩) ht.close (S.Kpos Q) Q.lpos
    (Q.width_score S.one) hl
  rw [Batch.side,Batch.side,←exp_add,exp_le_exp]
  linarith only [h]

theorem gain (he : S.span/2 ≤ |S.dt z|) :
    P.slope*S.J ≤ P.m S.c^2-P.m z^2 := by
  apply S.band.gain_score ht.close
  have h₁ : P.τ ≤ 2*|S.dt z| * S.J :=
    (div_le_iff₀ S.pos).mp (by change S.span ≤ _; linarith only [he])
  have h₂ := pow_le_pow_left₀ P.short_pos.le h₁ 2
  rw [mul_pow,mul_pow,sq_abs] at h₂
  have h₃ : S.J^2 * (P.L*(50/S.K Q)) ≤ P.α*P.τ^2/8 := by
    rw [←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (S.Kpos Q)]
    change _ ≤ _ * Q.width S.J
    linarith only [Q.width_gain S.one]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ P.gain.le,
    mul_le_mul_of_nonneg_left ht.estimate (sq_nonneg S.J)]

theorem fringe (he : S.span/2 ≤ |S.dt z|) :
    Q.side S.c ≤ exp (-P.slope*Q.l*S.J) * Q.side z := by
  rw [Batch.side,Batch.side,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (ht.gain he) Q.lpos.le]

end tube

end Station

end Packet

end RobustWave
