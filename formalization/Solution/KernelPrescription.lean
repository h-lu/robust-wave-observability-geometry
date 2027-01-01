module

public import Solution.EndpointChain

/-! Reality at the center time, vanishing cross terms, and positivity of the two prescription weights. -/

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


theorem phase_real (h : 0 < T) (s : ℝ) : (distC 0 T (pt 0 s)).im = 0 := by
  have h₀ := eq_im (0:Vec 1) h (pt 0 s)
  rw [show (pt 0 s).1 = 0 from rfl,mul_zero] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left (distC_pos _ h _).ne'

theorem wave_real (h : 0 < T) (N s : ℝ) (k : ℕ) : (wave k 0 T N (pt 0 s)).im = 0 := by
  let y := (N:ℂ) * T
  let z := (N:ℂ) * distC 0 T (pt 0 s)
  change Complex.imCLM (∫ x in Icc (0:ℝ) 1, part 1 k y z x) = 0
  rw [← Complex.imCLM.integral_comp_comm (StarFront.Kernel.int 1 k y z)]
  apply integral_eq_zero_of_ae
  filter_upwards with a
  simp [StarFront.Kernel.part,Complex.exp_im,y,z,phase_real h]

theorem lead_real (h : 0 < T) (N s : ℝ) :
    (lead 0 T N (pt 0 s)).re = ‖lead 0 T N (pt 0 s)‖ := by
  rw [lead,leading_norm,leading,carrier,Complex.norm_exp]
  simp [argument,Complex.exp_re,phase_real h]

def raw (v : Bool) (T N t s : ℝ) := read v (wave 0 0 T N (pt t s))
def slope (v : Bool) (T N t s : ℝ) := read v (D θ (wave 0 0 T N) (pt t s))
def amount (v : Bool) (T N s : ℝ) := if v then slope v T N 0 s else raw v T N 0 s

theorem raw_zero (h : 0 < T) (N s : ℝ) : raw true T N 0 s = 0 := by
  rw [raw,read_true,wave_real h,neg_zero]

theorem slope_zero (h : 0 < T) (N s : ℝ) : slope false T N 0 s = 0 := by
  rw [slope,read_false,D_wave _ _ h,D_distC _ h]
  simp [momentum,clock,pt,Complex.inv_re,Complex.inv_im,
    show (distC 0 T (0,s • axis 0)).im = 0 from phase_real h s,
    show (wave 1 0 T N (0,s • axis 0)).im = 0 from wave_real h N s 1]

namespace Room
variable (h : Room M T)
include h
theorem amount_lower (v : Bool) (hn : 1 ≤ N) (hs : |s| ≤ M) :
    ‖lead 0 T N (pt 0 s)‖ / 2 ≤ amount v T N s := by
  have hp := h.enter hn (t:=0) (by rw [abs_zero]; linarith [h.size]) hs
  have h₁ := lead_real h.pos N s
  have h₂ := hp.lead_pos le_rfl
  cases v
  · have hu := (Complex.abs_re_le_norm _).trans (hp.amplitude le_rfl)
    rw [Complex.sub_re,abs_le] at hu
    change _ ≤ (wave 0 0 T N (pt 0 s)).re
    linarith
  have hu := (Complex.abs_im_le_norm _).trans (hp.time_error le_rfl)
  rw [Complex.sub_im,Complex.mul_I_im,abs_le] at hu
  change _ ≤ slope true T N 0 s
  rw [slope,read_true,D_wave _ _ h.pos,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero, zero_mul,add_zero,neg_mul,neg_neg,Pi.mul_apply]
  apply le_trans _ (le_mul_of_one_le_left _ hn) <;> linarith
end Room

end Transmute

end RobustWave
