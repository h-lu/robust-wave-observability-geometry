module

public import Solution.SentBounds

/-! Initial displacement and velocity of the two transmuted paths. -/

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


def shot (v : Bool) (u : ℝ → V) := if v then deriv u 0 else u 0

omit [CompleteSpace V] in
theorem shot_eq (v : Bool) (ρ : Window) (ht : 0 < T) (N : ℝ) (hu : Continuous u) :
    shot v (send ρ v T N u) = gain ρ v T N • ∫ s, weight ρ v T N s • u s := by
  cases v
  · change send ρ false T N u 0 = _
    simp only [send,pour,crop,weight,amount,Bool.false_eq_true,ite_false,raw,
      smul_smul,mul_comm]
  change deriv (send ρ true T N u) 0 = _
  rw [send_deriv ρ true ht _ hu]
  simp only [pour,crop,weight,amount,ite_true,slope,smul_smul,mul_comm]

omit [CompleteSpace V] in
theorem shot_other (v : Bool) (ρ : Window) (ht : 0 < T) (N : ℝ) (hu : Continuous u) :
    shot (!v) (send ρ v T N u) = 0 := by
  have h₁ (s : ℝ) : read true (wave 0 0 T N (pt 0 s)) = 0 := raw_zero ht N s
  have h₂ (s : ℝ) : read false (D θ (wave 0 0 T N) (pt 0 s)) = 0 := slope_zero ht N s
  cases v
  · change deriv (send ρ false T N u) 0 = _
    rw [send_deriv ρ false ht _ hu]
    simp only [pour,h₂,zero_smul,integral_zero,smul_zero]
  change send ρ true T N u 0 = _
  simp only [send,pour,h₁,zero_smul,integral_zero,smul_zero]

theorem Room.shot_limit (h : Room M T) (hρ : ρ.rOut ≤ M) (v : Bool) (hu : Continuous u) :
    Tendsto (fun N ↦ shot v (send ρ v T N u)) atTop (𝓝 (u 0)) := by
  simp_rw [shot_eq v ρ h.pos _ hu]
  exact h.center hρ v hu

end Transmute

end RobustWave
