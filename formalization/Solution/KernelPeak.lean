module

public import Solution.KernelGain
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-! Uniform concentration of the normalized prescribing weights. -/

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


def peak (ρ : Window) (v : Bool) (T N s : ℝ) := gain ρ v T N * weight ρ v T N s

theorem large (ρ : Window) : ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ 1/N ≤ ρ.rIn := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/ρ.rIn)] with N hn hh
  exact ⟨hn,(div_le_iff₀ (zero_lt_one.trans_le hn)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ ρ.rIn_pos).mp hh)⟩

theorem peak_off (hρ : ρ.rOut ≤ M) (v : Bool) (T N : ℝ) {s : ℝ} (hs : s ∉ J M) :
    peak ρ v T N s = 0 := by
  have he : ρ s = 0 := by_contra fun h ↦ hs (abs_le.mp (support hρ h))
  simp [peak,weight,he]

namespace Room
variable (h : Room M T)
include h

theorem upper_amount (v : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ s, |s| ≤ M →
      |amount v T N s| ≤ C * N * exp (-N * (s^2 / (6*T))) := by
  have ht : |(0:ℝ)| ≤ M := by rw [abs_zero]; linarith [h.size]
  cases v
  · obtain ⟨C,hC,hc⟩ := h.control 0
    refine ⟨C,hC,fun N hn s hs ↦ ?_⟩
    refine (read_bound false _).trans ((hc N hn _ ht s hs).trans ?_)
    rw [pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hn) (exp_pos _).le
  obtain ⟨C,hC,hc⟩ := h.control 1
  refine ⟨C,hC,fun N hn s hs ↦ ?_⟩
  have hh := hc N hn _ ht s hs
  rw [pow_one] at hh
  exact (read_bound true _).trans hh

theorem vanishes (hρ : ρ.rOut ≤ M) (v : Bool) {U : Set ℝ} (hu : U ∈ 𝓝 0) :
    TendstoUniformlyOn (peak ρ v T) 0 atTop (J M \ U) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨C,hC,hc⟩ := h.upper_amount v
  have ht := h.pos
  have hr : 0 < ε^2/(6*T) := by positivity
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) _ hr).const_mul
    ((charge M T)⁻¹*C)
  simp only [rpow_natCast,mul_zero] at hh
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [large ρ,hh.eventually (gt_mem_nhds hδ)] with N hN hd s hs
  have hs' : ε ≤ |s| := le_of_not_gt fun hl ↦ hs.2
    (hsub (by rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs];exact hl))
  have hn := zero_le_one.trans hN.1
  have hg := h.gain_bounds hρ v hN.1 hN.2
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,peak,abs_mul,abs_of_pos hg.1,weight,
    abs_mul,abs_of_nonneg ρ.nonneg]
  apply lt_of_le_of_lt _ hd
  refine (mul_le_mul hg.2.1 (mul_le_mul ρ.le_one (hc N hN.1 s (abs_le.mpr hs.1))
    (abs_nonneg _) zero_le_one) (mul_nonneg ρ.nonneg (abs_nonneg _)) (hg.1.le.trans hg.2.1)).trans ?_
  rw [one_mul,show (charge M T)⁻¹*C * (N^3 * exp (-(ε^2/(6*T))*N)) =
    ((charge M T)⁻¹*N^2) * (C*N*exp (-N * (ε^2/(6*T)))) by ring]
  apply mul_le_mul_of_nonneg_left _ (hg.1.le.trans hg.2.1)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hn)
  exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ hε.le hs' 2).trans_eq (sq_abs _)) (by positivity)
end Room

end Transmute

end RobustWave
