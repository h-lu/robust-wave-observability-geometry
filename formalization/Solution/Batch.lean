module

public import Solution.BandScore

/-! The packet parameters for one real mass. The inverse transverse width is the fourth power of the local scale. -/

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
structure Batch (P : Region d) where
  N : ℝ
  T : ℝ
  l : ℝ
  μ : ℝ
  mass : 1 ≤ N
  far : Kernel.Far d P.M T
  cost : 1 ≤ l
  link : N*P.r^2 = 1000*T*l
  large : 4 ≤ μ
  carrier : N ≤ μ
  shift : T ≤ μ
  small : 50 ≤ P.τ*μ
  gain : 400*P.L ≤ P.α*P.τ^2*μ
  budget : 600*P.L*l ≤ P.a*μ

namespace Batch
variable (Q : Batch P)

def scale (J : ℝ) := Q.μ * J
def width (J : ℝ) := Q.scale J ^ 4
def side (z : Flat d) := exp (-Q.l * P.m z ^ 2)
def env (z : Flat d) := Kernel.envelope P.p Q.T Q.N z
def core := Kernel.core P.p Q.T Q.N

theorem patch (hz : P.Active z) : Kernel.Patch P.p P.M Q.T Q.N z :=
  ⟨Q.mass,P.large,Q.far,hz.time,hz.space⟩

theorem Tpos : 0 < Q.T := by
  have ht := Q.far
  unfold Kernel.Far at ht
  exact lt_of_lt_of_le (by have := P.large; have := cosh_pos 1; positivity) ht

theorem Npos : 0 < Q.N := zero_lt_one.trans_le Q.mass
theorem lpos : 0 < Q.l := zero_lt_one.trans_le Q.cost
theorem μpos : 0 < Q.μ := lt_of_lt_of_le (by norm_num) Q.large
theorem side_pos (z : Flat d) : 0 < Q.side z := exp_pos _
theorem env_pos (z : Flat d) : 0 < Q.env z := exp_pos _

variable {J : ℝ} (hj : 1 ≤ J)
include hj

theorem μ_le : Q.μ ≤ Q.scale J := le_mul_of_one_le_right Q.μpos.le hj
theorem scale_high : 4 ≤ Q.scale J := Q.large.trans (Q.μ_le hj)
theorem scale_pos : 0 < Q.scale J := Q.μpos.trans_le (Q.μ_le hj)
theorem scale_width : Q.scale J ≤ Q.width J :=
  le_self_pow₀ (by linarith [Q.scale_high hj]) (by norm_num)

theorem width_high : 4 ≤ Q.width J := (Q.scale_high hj).trans (Q.scale_width hj)
theorem width_pos : 0 < Q.width J := (Q.scale_pos hj).trans_le (Q.scale_width hj)
theorem width_mass : Q.N ≤ Q.width J :=
  (Q.carrier.trans (Q.μ_le hj)).trans (Q.scale_width hj)

theorem width_lower (n : ℕ) (hn : n ≤ 4) : Q.μ * J^n ≤ Q.width J := by
  rw [width,scale,mul_pow]
  have hm : 1 ≤ Q.μ := by linarith [Q.large]
  gcongr
  exact le_self_pow₀ hm (by norm_num)

theorem width_short : 50 / Q.width J ≤ P.τ/J := by
  have hp := lt_of_lt_of_le zero_lt_one hj
  rw [div_le_div_iff₀ (Q.width_pos hj) hp]
  have hh := Q.width_lower hj 1 (by norm_num)
  rw [pow_one] at hh
  linarith only [mul_le_mul_of_nonneg_right Q.small hp.le,
    mul_le_mul_of_nonneg_left hh P.short_pos.le]

theorem width_gain : 400*P.L*J^2 ≤ P.α*P.τ^2*Q.width J := by
  have hg := mul_le_mul_of_nonneg_right Q.gain (sq_nonneg J)
  have hh := mul_le_mul_of_nonneg_left (Q.width_lower hj 2 (by norm_num))
    (mul_nonneg P.gain.le (sq_nonneg P.τ))
  linarith only [hg,hh]

theorem width_score : 600*P.L*Q.l*J^3 ≤ P.a*Q.width J := by
  have hg := mul_le_mul_of_nonneg_right Q.budget (show 0 ≤ J^3 by have := zero_le_one.trans hj; positivity)
  have hh := mul_le_mul_of_nonneg_left (Q.width_lower hj 3 (by norm_num)) P.margin.le
  linarith only [hg,hh]

end Batch

end Packet

end RobustWave
