module

public import Solution.KernelRoom

/-! Exponential suppression of every differentiated endpoint defect on a fixed slab. -/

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


def chord (T : ℝ) (z : E) := (T:ℂ) - distC 0 T z * (Real.cosh 1:ℝ)
def edge (T N : ℝ) (z : E) := Complex.exp ((N:ℂ) * chord T z)
def base (T : ℝ) (z : E) := -(distC 0 T z)⁻¹ * (sinh 1:ℝ)
def residue (T N : ℝ) (z : E) := (N:ℂ) * (base T * edge T N) z

theorem chord_reg (ht : 0 < T) : Sm (chord T) :=
  contDiff_const.sub ((distC_reg _ ht).mul contDiff_const)

theorem edge_reg (ht : 0 < T) (N : ℝ) : Sm (edge T N) :=
  (contDiff_const.mul (chord_reg ht)).cexp

theorem base_reg (ht : 0 < T) : Sm (base T) :=
  (((distC_reg 0 ht).inv (fun z ↦ ne _ ht z)).neg).mul contDiff_const

theorem residue_reg (ht : 0 < T) (N : ℝ) : Sm (residue T N) :=
  contDiff_const.mul ((base_reg ht).mul (edge_reg ht N))

theorem residual_eq (ht : 0 < T) (N : ℝ) (z : E) :
    Aperture.box (wave 0 0 T N) z - (N:ℂ)^2 * wave 0 0 T N z = residue T N z := by
  rw [equation le_rfl _ ht]
  simp only [residue,Pi.mul_apply,edge,base,chord,endpoint,pow_one,mul_sub,← mul_assoc]
  ring

namespace Room
variable (h : Room M T)
include h
theorem terminal : Chain (fun _ ↦ edge T) M (fun N _ ↦ exp (-(cosh 1-1)*N)) := by
  refine ⟨fun _ N ↦ edge_reg h.pos _,fun _ ↦ ⟨D θ (chord T),D_reg (chord_reg h.pos) _,?_⟩,
    fun _ ↦ ⟨1,one_pos,?_⟩,fun _ _ ↦ (exp_pos _).le⟩
  · intro N
    ext1 z
    have hu := (((chord_reg h.pos).differentiable (by simp) z).hasFDerivAt.const_mul (N:ℂ)).cexp
    apply (DFunLike.congr_fun hu.fderiv θ).trans
    simp only [edge,D,smul_apply,smul_eq_mul]
    ring
  intro N hn z hz
  have hr := (h.patch hn hz).re_pos
  have ht := distC_ge (0:Vec 1) h.pos z
  rw [edge,Complex.norm_exp,one_mul,exp_le_exp]
  simp only [chord,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero]
  have hc := mul_le_mul_of_nonneg_left (show 1 ≤ (distC (0:Vec 1) T z).re from hr)
    (sub_nonneg.mpr (one_le_cosh 1))
  nlinarith only [mul_le_mul_of_nonneg_left (show T - (distC 0 T z).re * cosh 1 ≤
    -(cosh 1-1) by linarith) (zero_le_one.trans hn)]

theorem terminal_control (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, 1 ≤ N → ∀ t, |t| ≤ M → ∀ s, |s| ≤ M →
      ‖tick k (residue T N) (pt t s)‖ ≤ C * N^(k+1) * exp (-(cosh 1-1)*N) := by
  obtain ⟨C,hC,hc⟩ := h.terminal.control k 0 (base_reg h.pos)
  refine ⟨C,hC,fun N hn t ht s hs ↦ ?_⟩
  have hz : ‖pt t s‖ ≤ M := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨ht,by simpa [sub_zero] using (norm_pt (t:=t) s).trans_le hs⟩
  have hp := zero_le_one.trans hn
  unfold residue
  rw [tick_scale (f:=base T * edge T N) ((base_reg h.pos).mul (edge_reg h.pos _)),
    norm_mul,Complex.norm_real,norm_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (hc N hn _ hz) hp).trans_eq (by ring)
end Room

end Transmute

end RobustWave
