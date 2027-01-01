module

public import Solution.KernelSend

/-! Differentiated transmutation and the cost of integrating a compactly supported vector path. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}
variable {ρ : Window}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {u w : ℝ → V}


omit [CompleteSpace V]
theorem iter_pour (v : Bool) (hf : Sm f) (hu : Continuous u) (hc : HasCompactSupport u) (k : ℕ) :
    iteratedDeriv k (pour v f u) = pour v (tick k f) u := by
  induction k generalizing f with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ',show deriv (pour v f u) = _ from
      funext fun t ↦ (action_derivative v hf hu hc t).deriv,ih (D_reg hf _),tick_next]

theorem pour_le (v : Bool) (u : ℝ → V) (hu : Continuous u) (hc : HasCompactSupport u)
    {P : ℝ} (hh : ∀ s, u s ≠ 0 → ‖f (pt t s)‖ ≤ P) :
    ‖pour v f u t‖ ≤ P * ∫ s, ‖u s‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((hu.integrable_of_hasCompactSupport hc).norm.const_mul P) ?_
  filter_upwards with s
  by_cases hs : u s = 0
  · simp [hs]
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((read_bound v _).trans (hh s hs)) (norm_nonneg _)

theorem iter_send (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Sm u) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (send ρ v T N u) t =
      gain ρ v T N • pour v (tick k (wave 0 0 T N)) (crop ρ u) t := by
  have hh := (crop_smooth ρ hu).continuous
  have hf := wave_reg 0 (0:Vec 1) ht N
  have hc := crop_support ρ u
  change iteratedDeriv k (gain ρ v T N • pour v (wave 0 0 T N) (crop ρ u)) t = _
  rw [iteratedDeriv_const_smul ((action_smooth v hf hh hc).contDiffAt.of_le (by simp)),
    iter_pour v hf hh hc]

theorem iter_spill (ρ : Window) (v : Bool) (ht : 0 < T) (N : ℝ) (hu : Sm u) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (spill ρ v T N u) t =
      gain ρ v T N • (pour v (tick k (residue T N)) (crop ρ u) t +
        pour v (tick k (wave 0 0 T N)) (fringe ρ u) t) := by
  have hh := (crop_smooth ρ hu).continuous
  have hj := (fringe_reg ρ hu).continuous
  have hf := wave_reg 0 (0:Vec 1) ht N
  have hc := crop_support ρ u
  have hd := fringe_support ρ u
  have he := action_smooth v (residue_reg ht N) hh hc
  have hl := action_smooth v hf hj hd
  change iteratedDeriv k (gain ρ v T N • (pour v (residue T N) (crop ρ u) +
    pour v (wave 0 0 T N) (fringe ρ u))) t = _
  rw [iteratedDeriv_const_smul (show ContDiffAt ℝ k
    (pour v (residue T N) (crop ρ u) + pour v (wave 0 0 T N) (fringe ρ u)) t from
    (he.add hl).contDiffAt.of_le (by simp)),
    iteratedDeriv_add (he.contDiffAt.of_le (by simp)) (hl.contDiffAt.of_le (by simp)),
    iter_pour v (residue_reg ht N) hh hc,iter_pour v hf hj hd]

end Transmute

end RobustWave
