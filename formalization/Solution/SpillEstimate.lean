module

public import Solution.PourEstimate

/-! Uniform exponential bounds on the two contributions from the endpoint and the cutoff. -/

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


def margin (T : ℝ) (ρ : Window) := min (cosh 1 - 1) (ρ.rIn^2 / (6*T))

theorem margin_pos (ht : 0 < T) (ρ : Window) : 0 < margin T ρ := by
  have hp := ρ.rIn_pos
  exact lt_min (sub_pos.mpr (one_lt_cosh.mpr one_ne_zero)) (by positivity)

omit [CompleteSpace V] in
theorem crop_mem (hρ : ρ.rOut ≤ M) (hs : crop ρ u s ≠ 0) : |s| ≤ M := by
  exact support hρ (fun he ↦ hs (by rw [crop,he,zero_smul]))

omit [CompleteSpace V] in
theorem fringe_mem (hρ : ρ.rOut ≤ M) (hs : fringe ρ u s ≠ 0) : |s| ∈ Icc ρ.rIn M :=
  ⟨le_of_not_gt fun hi ↦ hs (fringe_zero ρ u (.inl hi)),
    le_of_not_gt fun ho ↦ hs (fringe_zero ρ u (.inr (hρ.trans_lt ho)))⟩

namespace Room
variable (h : Room M T)
include h
omit [CompleteSpace V]

theorem bound_integrals (hρ : ρ.rOut ≤ M) (v : Bool) (hu : Sm u) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ t, |t| ≤ M →
      ‖pour v (tick k (residue T N)) (crop ρ u) t +
        pour v (tick k (wave 0 0 T N)) (fringe ρ u) t‖ ≤
          C * N^(k+1) * exp (-margin T ρ * N) := by
  obtain ⟨A,hA,ha⟩ := h.terminal_control k
  obtain ⟨B,hB,hb⟩ := h.control k
  let a := ∫ s, ‖crop ρ u s‖
  let b := ∫ s, ‖fringe ρ u s‖
  have hp : 0 ≤ a := integral_nonneg fun _ ↦ norm_nonneg _
  have hq : 0 ≤ b := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨1+A*a+B*b,by positivity,fun N hn t ht ↦ ?_⟩
  have hN := zero_le_one.trans hn
  have hu₁ := pour_le (t:=t) v _ (crop_smooth ρ hu).continuous (crop_support _ _)
    (fun s hs ↦ ha N hn t ht s (crop_mem hρ hs))
  have hu₂ := pour_le (t:=t) (f:=tick k (wave 0 0 T N)) v _ (fringe_reg ρ hu).continuous
    (fringe_support _ _) (P := B*N^(k+1)*exp (-margin T ρ*N)) (fun s hs ↦ by
      obtain ⟨hi,ho⟩ := fringe_mem hρ hs
      refine (hb N hn t ht s ho).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by omega)) hB.le) ?_
        (exp_pos _).le (by positivity))
      rw [exp_le_exp,neg_mul,neg_mul,mul_comm N]
      apply neg_le_neg
      have ht' := h.pos
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (div_le_div_of_nonneg_right ((pow_le_pow_left₀ ρ.rIn_pos.le hi 2).trans_eq
          (sq_abs _)) (by positivity))) hN)
  have ht' : exp (-(cosh 1-1)*N) ≤ exp (-margin T ρ*N) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hN)
  refine (norm_add_le _ _).trans ((add_le_add hu₁ hu₂).trans ?_)
  change A*N^(k+1)*exp (-(cosh 1-1)*N)*a + B*N^(k+1)*exp (-margin T ρ*N)*b ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ A*N^(k+1)*a by positivity),
    show 0 ≤ N^(k+1)*exp (-margin T ρ*N) by positivity]
end Room

end Transmute

end RobustWave
