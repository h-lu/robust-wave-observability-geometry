module

public import Solution.KernelCharge

/-! Normalization by the exact amount inside a smooth compact window. -/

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
abbrev Window := ContDiffBump (0:ℝ)
variable {ρ : Window}


theorem at_center (v : Bool) (hf : Sm f) : Continuous (fun s ↦ read v (f (pt 0 s))) := by
  have h₀ : Continuous fun s : ℝ ↦ ((0:ℝ),s) := continuous_const.prodMk continuous_id
  have hm := (read_smooth v hf).continuous.comp h₀
  simpa only [Function.comp_def] using hm

theorem amount_cont (h : 0 < T) (v : Bool) (N : ℝ) : Continuous (amount v T N) := by
  cases v
  · change Continuous (fun s ↦ read false (wave 0 0 T N (pt 0 s)))
    exact at_center _ (wave_reg _ _ h _)
  change Continuous (fun s ↦ read true (D θ (wave 0 0 T N) (pt 0 s)))
  exact at_center _ (D_reg (wave_reg _ _ h _) _)

def weight (ρ : Window) (v : Bool) (T N s : ℝ) := ρ s * amount v T N s

def gain (ρ : Window) (v : Bool) (T N : ℝ) := (∫ s, weight ρ v T N s)⁻¹

theorem weight_integrable (h : 0 < T) (ρ : Window) (v : Bool) (N : ℝ) :
    Integrable (weight ρ v T N) :=
  (ρ.continuous.mul (amount_cont h v N)).integrable_of_hasCompactSupport
    ρ.hasCompactSupport.mul_right

theorem support (hρ : ρ.rOut ≤ M) (h : ρ s ≠ 0) : |s| ≤ M := by
  have he : s ∈ tsupport ρ := subset_tsupport _ h
  rw [ρ.tsupport_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at he
  exact he.trans hρ

namespace Room
variable (h : Room M T)
include h

theorem nonneg (hρ : ρ.rOut ≤ M) (v : Bool) (hn : 1 ≤ N) (s : ℝ) :
    0 ≤ weight ρ v T N s := by
  by_cases he : ρ s = 0
  · simp [weight,he]
  exact mul_nonneg ρ.nonneg (h.amount_pos v hn (support hρ he)).le

theorem integral_lower (hρ : ρ.rOut ≤ M) (v : Bool) (hn : 1 ≤ N) (h₀ : 1/N ≤ ρ.rIn) :
    charge M T / N^2 ≤ ∫ s, weight ρ v T N s := by
  have hN := zero_lt_one.trans_le hn
  have hp := h.charge_pos
  have hi := weight_integrable h.pos ρ v N
  calc
    _ ≤ ∫ _ in Icc (-(1/N)) (1/N), charge M T / N := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith [one_div_pos.mpr hN]),
        smul_eq_mul]
      field_simp
      linarith
    _ ≤ ∫ s in Icc (-(1/N)) (1/N), weight ρ v T N s := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
        measurableSet_Icc fun s hs ↦ ?_
      have hu := abs_le.mpr hs
      have hz := ρ.one_of_mem_closedBall (x:=s)
        (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hu.trans h₀)
      rw [weight,hz,one_mul]
      exact h.amount_near v hn hu
    _ ≤ _ := setIntegral_le_integral hi (.of_forall (h.nonneg hρ v hn))

theorem gain_bounds (hρ : ρ.rOut ≤ M) (v : Bool) (hn : 1 ≤ N) (h₀ : 1/N ≤ ρ.rIn) :
    0 < gain ρ v T N ∧ gain ρ v T N ≤ (charge M T)⁻¹ * N^2 ∧
    gain ρ v T N * (∫ s, weight ρ v T N s) = 1 := by
  have hl := h.integral_lower hρ v hn h₀
  have hp := h.charge_pos
  have hn' := zero_lt_one.trans_le hn
  have hi := lt_of_lt_of_le (by positivity) hl
  unfold gain
  exact ⟨inv_pos.mpr hi,(inv_anti₀ (by positivity) hl).trans_eq
    (by field_simp),inv_mul_cancel₀ hi.ne'⟩
end Room

end Transmute

end RobustWave
