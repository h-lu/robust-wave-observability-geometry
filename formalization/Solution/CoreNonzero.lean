module

public import Solution.CoreReal

/-! The real field or its first Lorentz generator has a quantitative lower bound through the zeros of the real part. This will allow the fixed core coefficient in the interior of the star. -/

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

open Layer

theorem velocity (hd : 1 ≤ d) (hs : |core p T N w| < ‖lead p T N w‖ / 4) :
    N * ‖lead p T N w‖ / 2 ≤ |δ (1,0) (core p T N) w| := by
  let e := lead p T N w
  let m := wave 1 p T N w * D (1,0) (distC p T) w
  have hr : |core p T N w - e.re| ≤ ‖e‖/256 :=
    (Complex.abs_re_le_norm _).trans (h.amplitude hd)
  have hi : |m.re + e.im| ≤ ‖e‖/16 := by
    have he := (Complex.abs_re_le_norm _).trans (h.time_error hd)
    rw [Complex.sub_re,Complex.mul_I_re,sub_neg_eq_add] at he
    exact he
  have he' : |e.re| ≤ |core p T N w| + ‖e‖/256 := by
    have hg := (abs_sub_abs_le_abs_sub e.re (core p T N w))
    rw [abs_sub_comm e.re] at hg
    linarith
  have ht := abs_sub_abs_le_abs_sub e.im (-m.re)
  rw [sub_neg_eq_add,add_comm e.im,abs_neg] at ht
  have hh : ‖e‖/2 ≤ |m.re| := by
    change |core p T N w| < ‖e‖/4 at hs
    linarith [Complex.norm_le_abs_re_add_abs_im e,norm_nonneg e]
  rw [core_der _ h.Tpos,abs_mul,abs_neg,abs_of_pos h.Npos,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh h.Npos.le

theorem component (hd : 1 ≤ d) (i : Fin d) :
    ((d:ℝ)+1) * |δ (0,axis i) (core p T N) w| ≤ N * ‖lead p T N w‖ / 128 := by
  let e := D (0,axis i) (distC p T) w
  have hh := Complex.abs_re_le_norm (wave 1 p T N w * e)
  rw [norm_mul] at hh
  have he := h.space_small i
  change ((d:ℝ)+1)*‖e‖ ≤ 1/256 at he
  have hq := mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_right (h.wave_one_bound hd) (norm_nonneg e)))
    (show 0 ≤ ((d:ℝ)+1) * N from mul_nonneg (by positivity) h.Npos.le)
  rw [core_der _ h.Tpos,abs_mul,abs_neg,abs_of_pos h.Npos]
  linarith only [hq,mul_le_mul_of_nonneg_left he
    (mul_nonneg h.Npos.le (norm_nonneg (lead p T N w)))]

theorem spatial (hd : 1 ≤ d) :
    (∑ i : Fin d, δ (0,axis i) (core p T N) w ^ 2) ≤ (N * ‖lead p T N w‖ / 4)^2 := by
  let L := N * ‖lead p T N w‖
  have hl : 0 < L := mul_pos h.Npos (h.lead_pos hd)
  let c := (d:ℝ) + 1
  have hc : 1 ≤ c := by unfold c; simp
  have hd' : (d:ℝ) ≤ c^2 := by unfold c; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (zero_lt_one.trans_le hc))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin d, (L/128)^2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs (δ _ _ _),← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (abs_nonneg _)) (h.component hd i) 2
    _ = (d:ℝ) * (L/128)^2 := by simp
    _ ≤ c^2 * (L/128)^2 := mul_le_mul_of_nonneg_right hd' (sq_nonneg _)
    _ ≤ c^2 * (L/4)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)

theorem lower_quad (hd : 1 ≤ d) (Ω : Set (Vec d)) :
    ‖lead p T N w‖ / 4 ≤ |core p T N w| ∨
      (N * ‖lead p T N w‖)^2 / 8 ≤ |Lorentz.Repair.Q (flat Ω) (core p T N) w| := by
  rcases le_or_gt (‖lead p T N w‖/4) |core p T N w| with h₀|h₀
  · exact .inl h₀
  right
  have hs := h.spatial hd
  have hv := pow_le_pow_left₀ (div_nonneg (mul_nonneg h.Npos.le (norm_nonneg _))
    (by norm_num)) (h.velocity hd h₀) 2
  rw [sq_abs] at hv
  rw [Lorentz.Repair.Q,real_form (core_reg p h.Tpos N) (core_reg p h.Tpos N)]
  simp only [← sq]
  apply le_trans _ (neg_le_abs _)
  linarith [sq_nonneg (N * ‖lead p T N w‖)]

theorem strength (hd : 1 ≤ d) (Ω : Set (Vec d)) :
    (‖lead p T N w‖ / 4)^2 ≤ (core p T N w)^2 +
      |Lorentz.Repair.Q (flat Ω) (core p T N) w| := by
  rcases h.lower_quad hd Ω with h'|h'
  · have hh := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num)) h' 2
    rw [sq_abs] at hh
    exact hh.trans (le_add_of_nonneg_right (abs_nonneg _))
  · have ht := le_mul_of_one_le_left (norm_nonneg (lead p T N w)) h.large
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (core p T N w)]

end Patch

end Kernel
end StarFront

end RobustWave
