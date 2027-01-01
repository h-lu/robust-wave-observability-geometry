module

public import Solution.ProfilePull
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Choosing a slowly growing truncation order uniformly over directions and scales. No analyticity of the transverse cutoff is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

open Aperture
variable {F : Profile d} {l K : ℝ}

theorem compact_estimate (hF : Sm F) (m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ closedBall (0 : Domain d) 2,
      ‖iteratedFDeriv ℝ m F x‖ ≤ t := by
  obtain ⟨a,ha⟩ := (isCompact_closedBall (0 : Domain d) 2).exists_bound_of_continuousOn
    (hF.continuous_iteratedFDeriv (m := m) (by simp)).continuousOn
  exact (eventually_ge_atTop a).mono fun t ht x hx ↦ (ha x hx).trans ht

theorem finite_estimate (d k m : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ l : ℝ, |l| ≤ 1 → ∀ x ∈ closedBall (0 : Domain d) 2,
      ‖iteratedFDeriv ℝ m (series d k l) x‖ ≤ t := by
  induction k with
  | zero =>
    filter_upwards [compact_estimate (term_reg d 0) m] with t ht l _ x hx
    rw [series_zero]; exact ht x hx
  | succ k ih =>
    obtain ⟨a,ha⟩ := eventually_atTop.1 ih
    obtain ⟨b,hb⟩ := eventually_atTop.1 (compact_estimate (term_reg d (k+1)) m)
    filter_upwards [eventually_ge_atTop (a+b)] with t ht l hl x hx
    have hs := (series_reg d k l).of_le (show (m:ℕ∞ω) ≤ ∞ by simp)
    have hu := (term_reg d (k+1)).of_le (show (m:ℕ∞ω) ≤ ∞ by simp)
    rw [series_succ]
    change ‖iteratedFDeriv ℝ m (series d k l + (l:ℂ)^(k+1) • term d (k+1)) x‖ ≤ t
    rw [iteratedFDeriv_add_apply hs.contDiffAt (show ContDiffAt ℝ m ((l:ℂ)^(k+1) • term d (k+1)) x from contDiffAt_const.smul hu.contDiffAt),
      iteratedFDeriv_const_smul_apply hu.contDiffAt]
    apply (norm_add_le _ _).trans
    refine (add_le_add (ha a le_rfl l hl x hx) ?_).trans ht
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hl)).trans
      (hb b le_rfl x hx)

def Budget (d k : ℕ) (t : ℝ) :=
  ∀ m ≤ k,
    (∀ l : ℝ, |l| ≤ 1 → ∀ x ∈ closedBall (0 : Domain d) 2,
      ‖iteratedFDeriv ℝ m (series d k l) x‖ ≤ t) ∧
    ∀ x ∈ closedBall (0 : Domain d) 2,
      ‖iteratedFDeriv ℝ m (squareP (term d k)) x‖ ≤ t

theorem budget_eventually (d k : ℕ) : ∀ᶠ t in atTop, Budget d k t := by
  unfold Budget
  apply (eventually_all_finite (finite_Iic k)).2
  exact fun m _ ↦ (finite_estimate d k m).and (compact_estimate (squareP_reg (term_reg d k)) m)

open scoped Classical in
def order (d : ℕ) (K : ℝ) := Nat.findGreatest (fun k ↦ Budget d k K) ⌊K⌋₊

theorem order_large (d : ℕ) : Tendsto (order d) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [budget_eventually d k,eventually_ge_atTop (k:ℝ)] with K hb hk
  classical
  exact Nat.le_findGreatest (P := fun j ↦ Budget d j K) (Nat.le_floor hk) hb

theorem order_budget (d : ℕ) : ∀ᶠ K in atTop, Budget d (order d K) K := by
  filter_upwards [budget_eventually d 0] with K h
  classical
  exact Nat.findGreatest_spec (P := fun j ↦ Budget d j K) (Nat.zero_le _) h

end Packet

end RobustWave
