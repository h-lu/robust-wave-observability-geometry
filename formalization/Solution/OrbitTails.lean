module

public import Solution.OrbitProduct

/-! Polynomial state bounds and an order-independent exponential saving for the residual. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Real Lorentz.Repair
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k j : ℕ}
  {F : Site d → H →L[ℝ] ℝ} {W : ℝ → H} {A : ℝ → ℝ → H} {K O : Set (Site d)}
  {N M t : ℝ} {e₀ : ℝ → ℝ}


open Transmute Dirichlet
variable {T : ℝ} {ρ : Modes.Window} {W : ℝ → H}

theorem train_bound (hh : Room M T) (hρ : ρ.rOut ≤ M) (c : Bool) (h : Sm W) :
    OrbitBound (fun N ↦ send ρ c T N W) M (fun _ ↦ 1) := by
  refine ⟨fun N ↦ send_smooth ρ c hh.pos N h.continuous,fun _ ↦ zero_lt_one,fun k ↦ ?_⟩
  obtain ⟨C,_,hc⟩ := hh.send_bound hρ c h k
  filter_upwards [hc,eventually_ge_atTop C,eventually_ge_atTop 1] with N hN hn h₁ t ht
  rw [mul_one]
  apply (hN t ht).trans
  have hp := zero_le_one.trans h₁
  exact (mul_le_mul_of_nonneg_right hn (pow_nonneg hp _)).trans
    ((pow_succ' N (k+2)).symm.le.trans (pow_le_pow_right₀ h₁ (by omega)))

theorem tail_bound (hh : Room M T) (hρ : ρ.rOut ≤ M) (c : Bool) (h : Sm W) :
    OrbitBound (fun N ↦ spill ρ c T N W) M (fun N ↦ exp (-margin T ρ*N)) := by
  refine ⟨fun N ↦ spill_smooth ρ c hh.pos N h,fun _ ↦ exp_pos _,fun k ↦ ?_⟩
  obtain ⟨C,_,hc⟩ := hh.spill_bound hρ c h k
  filter_upwards [hc,eventually_ge_atTop C,eventually_ge_atTop 1] with N hN hn h₁ t ht
  apply (hN t ht).trans
  have hp := zero_le_one.trans h₁
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_right hn (pow_nonneg hp _)).trans (pow_succ' N (k+3)).symm.le

end Recovery

end RobustWave
