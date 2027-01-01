module

public import Solution.SelectedJets

/-! In any bounded band the mass parameters eventually satisfy every fixed derivative order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Real Rays Select
variable {p : Fuel} {α β a c b N : ℝ} {j k : ℕ}


open Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {P : ι → Fuel} {D : ι → ℝ}

theorem journey_rates (h : Journey R P D) (hd : ∀ᶠ i in R.l, D i ≤ b) :
    Rates R P := by
  have he : Rapid R (fun i ↦ exp (-(P i).l)) := by
    simpa using h.decay_bounded hd zero_lt_one
  refine ⟨h.thin,?_,h.mass,he⟩
  intro k
  have hk := (he.mul (h.carrier.pow k)).limit
  filter_upwards [hk.eventually_le_const (exp_pos (-(k:ℝ)))] with i hi
  have hp := (P i).pos
  simp only [Pi.mul_apply,Pi.pow_apply] at hi
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' (by positivity),
    log_exp,log_exp,log_pow] at hi
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (log_nonneg (P i).one)
  exact ⟨by linarith [(P i).budget],by linarith⟩

end Recovery.Compass.Plan

end RobustWave
