module

public import Solution.CorePhase

/-! Uniformly separated shift, bounded patch and large mass. Gaussian bounds and comparison with a common complex leading amplitude. -/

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

def Far (d : ℕ) (M T : ℝ) := 256 * ((d:ℝ)+1) * cosh 1 * M ≤ T

structure Patch (p : Vec d) (M T N : ℝ) (w : ℝ × Vec d) : Prop where
  large : 1 ≤ N
  size : 1 ≤ M
  far : Far d M T
  time : |w.1| ≤ M
  space : ‖w.2-p‖ ≤ M

def argument (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) := (N:ℂ) * distC p T w
def lead (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) :=
  leading d (N * (T:ℂ)) (argument p T N w)
def width (p : Vec d) (T : ℝ) (w : ℝ × Vec d) := (distC p T w).re - T
def envelope (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) := exp (-N * width p T w)

theorem carrier_norm (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) :
    ‖carrier (N * (T:ℂ)) (argument p T N w)‖ = envelope p T N w := by
  rw [carrier,Complex.norm_exp,envelope,width,argument]
  simp
  ring

theorem lead_norm (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) :
    ‖lead p T N w‖ = envelope p T N w * mass d 0 (N*(distC p T w).re) := by
  rw [lead,leading_norm,carrier_norm]; simp [argument]

namespace Patch
variable (h : Patch p M T N w)

include h
theorem far' : 256 * ((d:ℝ)+1)*M ≤ T := by
  apply le_trans _ h.far
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_cosh 1))
    (zero_le_one.trans h.size)

theorem shift : 256*M ≤ T := by
  nlinarith only [h.far',mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (zero_le_one.trans h.size)]

theorem shift' : M ≤ T := by linarith [h.shift,h.size]

theorem Tpos : 0 < T := (zero_lt_one.trans_le h.size).trans_le h.shift'
theorem Npos : 0 < N := zero_lt_one.trans_le h.large
theorem re_pos : 1 ≤ (distC p T w).re :=
  h.size.trans (h.shift'.trans (distC_ge p h.Tpos w))

theorem re_le : (distC p T w).re ≤ T + ‖w.2-p‖ := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) (imag_le p h.Tpos w) 2
  rw [sq_abs,sq_abs] at hi
  have he := eq_re p h.Tpos w
  nlinarith [h.Tpos,h.re_pos,norm_nonneg (w.2-p)]

theorem width_bounds :
    ‖w.2-p‖^2/(6*T) ≤ width p T w ∧ width p T w ≤ ‖w.2-p‖^2/T := by
  let L := (distC p T w).re
  have hT := h.Tpos
  have hL : 0 < L := zero_lt_one.trans_le h.re_pos
  have hl : T ≤ L := distC_ge p hT w
  have hu : L ≤ 2*T := by unfold L; linarith [h.re_le,h.space,h.shift']
  have ht : w.1^2 ≤ L^2 := by
    rw [←sq_abs w.1]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.time.trans (h.shift'.trans hl)) 2
  have hh : L^2 * ‖w.2-p‖^2 = (L-T) * ((L+T)*(L^2+w.1^2)) := by
    rw [← factor_eq p hT]; unfold L; ring
  have h₁ : (L+T)*(L^2+w.1^2) ≤ 6*T*L^2 := by
    apply (mul_le_mul (show L+T ≤ 3*T by linarith) (show L^2+w.1^2 ≤ 2*L^2 by linarith)
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  have h₂ : T*L^2 ≤ (L+T)*(L^2+w.1^2) :=
    mul_le_mul (by linarith) (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by positivity)
  change _ ≤ L-T ∧ L-T ≤ _
  rw [div_le_iff₀ (by positivity : 0 < 6*T),le_div_iff₀ hT]
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
    linarith only [hh,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hl)]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
    linarith only [hh,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)]

theorem arg_ge : N*T ≤ (argument p T N w).re := by
  simp only [argument,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (distC_ge p h.Tpos w) h.Npos.le

theorem arg_ge_one : 1 ≤ (argument p T N w).re :=
  (one_le_mul_of_one_le_of_one_le h.large (h.size.trans h.shift')).trans h.arg_ge

theorem arg_im : |(argument p T N w).im| ≤ N*M := by
  simp only [argument,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [abs_mul,abs_of_pos h.Npos]
  exact mul_le_mul_of_nonneg_left ((imag_le p h.Tpos w).trans h.time) h.Npos.le

theorem mass_error (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ N*M) :
    r * (mass d 2 (argument p T N w).re - mass d 0 (argument p T N w).re) ≤
      mass d 0 (argument p T N w).re / 256 := by
  have hm := first_moment hd (argument p T N w).re
  have hh : 256*r*((d:ℝ)*cosh 1) ≤ (argument p T N w).re := by
    apply le_trans _ h.arg_ge
    have hp := mul_le_mul_of_nonneg_left h.far h.Npos.le
    nlinarith only [hp,mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ (d:ℝ)*cosh 1 from mul_nonneg (by positivity) (cosh_pos _).le),
      mul_nonneg (mul_nonneg h.Npos.le (zero_le_one.trans h.size)) (cosh_pos 1).le]
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.arg_ge_one)
  linarith only [mul_le_mul_of_nonneg_left hm hr,mul_le_mul_of_nonneg_right hh
    (mass_nonneg d 0 (argument p T N w).re)]

end Patch

end Kernel
end StarFront

end RobustWave
