module

public import Solution.KernelClock

/-! Uniform polynomial loss per derivative for a hierarchy with a common spatial bound. -/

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


structure Chain (G : ℕ → ℝ → E → ℂ) (M : ℝ) (W : ℝ → E → ℝ) : Prop where
  smooth : ∀ j N, Sm (G j N)
  step : ∀ j, ∃ g, Sm g ∧ ∀ N, D θ (G j N) = fun z ↦ (N:ℂ) * (g z * G (j+1) N z)
  start : ∀ j, ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ z : E, ‖z‖ ≤ M →
    ‖G j N z‖ ≤ C * W N z
  pos : ∀ N z, 0 ≤ W N z

variable {G : ℕ → ℝ → E → ℂ} {W : ℝ → E → ℝ}

theorem Chain.control (h : Chain G M W) (k j : ℕ) (hf : Sm f) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ z : E, ‖z‖ ≤ M →
      ‖tick k (f * G j N) z‖ ≤ C * N^k * W N z := by
  induction k generalizing j f with
  | zero =>
    obtain ⟨C,hC,hc⟩ := h.start j
    obtain ⟨B,hb⟩ := (isCompact_closedBall (0:E) M).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine ⟨(1+|B|)*C,by positivity,fun N hn z hz ↦ ?_⟩
    have he : ‖f z‖ ≤ 1+|B| := by
      have hu := hb z (by simpa using hz)
      linarith [le_abs_self B]
    rw [tick,Function.iterate_zero_apply,Pi.mul_apply,norm_mul,pow_zero,mul_one,mul_assoc]
    exact mul_le_mul he (hc N hn z hz) (norm_nonneg _) (by positivity)
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := h.step j
    obtain ⟨C,hC,hc⟩ := ih (j+1) (f:=f*g) (hf.mul hg)
    obtain ⟨B,hB,hb⟩ := ih j (D_reg hf θ)
    refine ⟨C+B,by positivity,fun N hn z hz ↦ ?_⟩
    have hp := zero_le_one.trans hn
    have ha : D θ (f * G j N) = (fun z ↦ (N:ℂ) * ((f*g)*G (j+1) N) z) +
        D θ f * G j N := by
      rw [D_mul hf (h.smooth _ _),he]
      ext1 y
      simp only [Pi.add_apply,Pi.mul_apply]
      ring
    have hs : Sm ((f*g)*G (j+1) N) := (hf.mul hg).mul (h.smooth _ _)
    rw [tick_next,ha,tick_add (g:=D θ f * G j N) (contDiff_const.mul hs)
      ((D_reg hf _).mul (h.smooth _ _)),tick_scale hs,Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,norm_of_nonneg hp]
    apply (add_le_add (mul_le_mul_of_nonneg_left (hc N hn z hz) hp) (hb N hn z hz)).trans
    have hw := h.pos N z
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ B*N^k*W N z by positivity)]

end Transmute

end RobustWave
