module

public import Solution.LicenseRates
public import Mathlib.Analysis.PSeries

/-! A summable budget with polynomial reciprocal. The selection argument acts once on the countable collection of all bands. -/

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

def allowance (j : ℕ) : ℝ := 1/((j:ℝ)+1)^2
def reserve := 4*(1+ ∑' j, allowance j)
def share (j : ℕ) := reserve⁻¹ * allowance j

theorem allowance_sum : Summable allowance := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  unfold allowance
  simpa using h

theorem allowance_pos (j : ℕ) : 0 < allowance j := by unfold allowance; positivity

theorem reserved : 1 ≤ reserve := by
  unfold reserve
  linarith [show 0 ≤ ∑' j, allowance j from tsum_nonneg (fun j ↦ (allowance_pos j).le)]

theorem share_mem (j : ℕ) : share j ∈ Ioc (0:ℝ) 1 := by
  have h := zero_lt_one.trans_le reserved
  have ha : allowance j ≤ 1 :=
    (div_le_one (by positivity : 0 < ((j:ℝ)+1)^2)).mpr (one_le_pow₀ (by simp))
  exact ⟨mul_pos (inv_pos.mpr h) (allowance_pos j),
    (mul_le_of_le_one_left (allowance_pos _).le (inv_le_one_of_one_le₀ reserved)).trans ha⟩

theorem share_sum : Summable share := allowance_sum.mul_left _
theorem share_risk : 2 * ∑' j, share j < 1 := by
  have h := zero_lt_one.trans_le reserved
  simp only [share,tsum_mul_left]
  rw [←div_eq_inv_mul,←mul_div_assoc,div_lt_one h]
  unfold reserve
  linarith [show 0 ≤ ∑' j, allowance j from tsum_nonneg (fun j ↦ (allowance_pos j).le)]

namespace Batch
variable (Q : Batch P) (Ω : Set (Vec d))

def price (j : ℕ) : ℝ := least (Q.License Ω (j+1))
def Ready := ∀ j : ℕ, available (Q.License Ω (j+1))

structure Chosen (u : Coeff P) : Prop where
  ready : Q.Ready Ω
  cube_mem : u ∈ cube (Index P)
  lower : ∀ (j : ℕ) (z : Flat d), P.band (j+1) z →
    cutoff d (Q.price Ω j) (share j) < (Q.readAt z u).size ∨
      1 ≤ Q.price Ω j * (Q.readAt z u).size

variable {Q Ω}

theorem Ready.license (hr : Q.Ready Ω) (j : ℕ) :
    Q.License Ω (j+1) (Q.price Ω j) := (hr j).spec

theorem Ready.choose (hr : Q.Ready Ω) : ∃ u, Q.Chosen Ω u := by
  obtain ⟨u,hu,he⟩ := simultaneous (fun j ↦ (hr.license j).site) share_mem share_sum share_risk
  refine ⟨u,hr,hu,?_⟩
  intro j z hz
  rcases (hr.license j).clear z hz with hg|ha
  · exact Or.inl (he j z ⟨hz,hg.2⟩)
  · exact Or.inr (ha u hu)

end Batch

end Packet

end RobustWave
