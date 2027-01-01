module

public import Solution.CoreScale

/-! The leading complex amplitude simultaneously controls the field and its first moment. The timelike phase derivative approximates i and the spatial components are small. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
namespace Kernel
open Real
variable {d k j : ℕ} {y z : ℂ} {s t r a b N : ℝ} {p x : Vec d}
variable {T : ℝ} {w u : ℝ × Vec d}

open Aperture
local notation "Sm" => ContDiff ℝ ∞

variable {M : ℝ}
namespace Patch
variable (h : Patch p M T N w)

include h

theorem amplitude (hd : 1 ≤ d) :
    ‖wave 0 p T N w - lead p T N w‖ ≤ ‖lead p T N w‖ / 256 := by
  unfold wave lead
  rw [leading_norm]
  refine (phase_compare d _ (argument p T N w)).trans ?_
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.mass_error hd (abs_nonneg _) h.arg_im) (norm_nonneg _)

theorem one_amp (hd : 1 ≤ d) :
    ‖wave 1 p T N w - lead p T N w‖ ≤ ‖lead p T N w‖ / 128 := by
  have hh : ‖wave 1 p T N w - wave 0 p T N w‖ ≤ ‖lead p T N w‖ / 256 := by
    unfold wave lead
    rw [leading_norm]
    refine (first_compare d _ (argument p T N w)).trans ?_
    have hl := h.mass_error hd zero_le_one (one_le_mul_of_one_le_of_one_le h.large h.size)
    rw [one_mul] at hl
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (wave 0 p T N w) _).trans
  linarith [h.amplitude hd]

theorem wave_one_bound (hd : 1 ≤ d) :
    ‖wave 1 p T N w‖ ≤ 2*‖lead p T N w‖ := by
  linarith [norm_le_norm_sub_add (wave 1 p T N w) (lead p T N w),h.one_amp hd,
    norm_nonneg (lead p T N w)]

theorem lead_lower (hd : 1 ≤ d) :
    envelope p T N w * ((1/(2*(N*(distC p T w).re)))^d * exp (-sinh 1)) ≤ ‖lead p T N w‖ := by
  rw [lead_norm]
  exact mul_le_mul_of_nonneg_left (lower hd (one_le_mul_of_one_le_of_one_le h.large h.re_pos))
    (exp_pos _).le

theorem lead_pos (hd : 1 ≤ d) : 0 < ‖lead p T N w‖ := by
  have hh := h.Npos
  have hu := distC_pos p h.Tpos w
  have he : 0 < envelope p T N w := exp_pos _
  exact (by positivity : 0 < envelope p T N w * ((1/(2*(N*(distC p T w).re)))^d *
    exp (-sinh 1))).trans_le (h.lead_lower hd)

theorem phase_norm : T ≤ ‖distC p T w‖ :=
  (distC_ge p h.Tpos w).trans (Complex.re_le_norm _)

theorem time_small : ‖D (1,0) (distC p T) w - Complex.I‖ ≤ 1/64 := by
  apply le_of_mul_le_mul_left _ (h.Tpos.trans_le h.phase_norm)
  rw [← norm_mul,mul_sub,clear p h.Tpos,momentum,inner_zero_right,Complex.ofReal_zero,
    add_zero,Complex.ofReal_one,one_mul,← sub_mul,norm_mul,Complex.norm_I,mul_one]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,clock,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add]
  rw [abs_of_nonpos (sub_nonpos.mpr (distC_ge p h.Tpos w))]
  linarith [abs_sub w.1 (distC p T w).im,imag_le p h.Tpos w,h.time,h.re_le,h.space,
    h.shift,h.phase_norm,h.size]

theorem space_small (i : Fin d) :
    ((d:ℝ)+1) * ‖D (0,axis i) (distC p T) w‖ ≤ 1/256 := by
  have he : ‖axis i‖ = 1 := by simp [axis]
  apply le_of_mul_le_mul_left _ (h.Tpos.trans_le h.phase_norm)
  rw [mul_left_comm,← norm_mul,clear p h.Tpos,momentum,Complex.ofReal_zero,zero_mul,
    mul_zero,zero_add,Complex.norm_real,Real.norm_eq_abs]
  have hi := abs_real_inner_le_norm (w.2-p) (axis i)
  rw [he,mul_one] at hi
  linarith only [h.phase_norm,h.far',
    mul_le_mul_of_nonneg_left (hi.trans h.space) (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem time_error (hd : 1 ≤ d) :
    ‖wave 1 p T N w * D (1,0) (distC p T) w - lead p T N w * Complex.I‖ ≤
      ‖lead p T N w‖ / 16 := by
  have he : wave 1 p T N w * D (1,0) (distC p T) w - lead p T N w * Complex.I =
      wave 1 p T N w * (D (1,0) (distC p T) w - Complex.I) +
        (wave 1 p T N w - lead p T N w)*Complex.I := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one]
  linarith [mul_le_mul (h.wave_one_bound hd) h.time_small (norm_nonneg _) (by positivity),
    h.one_amp hd,norm_nonneg (lead p T N w)]

end Patch

end Kernel
end StarFront

end RobustWave
