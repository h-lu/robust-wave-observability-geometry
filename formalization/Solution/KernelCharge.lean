module

public import Solution.KernelPrescription

/-! Polynomial lower bound on mass in a shrinking interval around the prescription point. -/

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


def charge (M T : ℝ) := exp (-1) * exp (-sinh 1) / (4 * (T+M))

namespace Room
variable (h : Room M T)
include h

theorem charge_pos : 0 < charge M T := by
  have hm := h.size
  have ht := h.pos
  unfold charge
  positivity

theorem amount_near (v : Bool) (hn : 1 ≤ N) (hs : |s| ≤ 1/N) :
    charge M T / N ≤ amount v T N s := by
  have hN := zero_lt_one.trans_le hn
  have hs' := hs.trans (one_div_le_one_div_of_le one_pos hn |>.trans_eq (one_div_one))
  have hv := hs'.trans h.size
  have hu := h.enter hn (t:=0) (by rw [abs_zero]; exact zero_le_one.trans h.size) hv
  have hr := hu.re_pos
  have hd := hu.re_le
  rw [norm_pt] at hd
  have ha : (distC 0 T (pt 0 s)).re ≤ T+M := by linarith
  have hw : exp (-1) ≤ envelope 0 T N (pt 0 s) := by
    apply exp_le_exp.mpr
    have hb := hu.width_bounds.2
    rw [norm_pt] at hb
    have hc : |s|^2 / T ≤ |s| := (div_le_iff₀ h.pos).mpr
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (hv.trans hu.shift') (abs_nonneg _))
    linarith [mul_le_mul_of_nonneg_left (hb.trans (hc.trans hs)) hN.le,
      mul_one_div_cancel hN.ne']
  apply le_trans _ (h.amount_lower v hn hv)
  refine le_trans ?_ (div_le_div_of_nonneg_right (hu.lead_lower le_rfl) zero_le_two)
  rw [pow_one]
  have hh := h.pos
  have hm := h.size
  unfold charge
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (by positivity :
      0 ≤ 1 / (2 * (N * (distC 0 T (pt 0 s)).re)) * exp (-sinh 1))) zero_le_two)
  have hP := exp_pos (-sinh 1)
  have hQ := exp_pos (-1)
  field_simp
  linarith

theorem amount_pos (v : Bool) (hn : 1 ≤ N) (hs : |s| ≤ M) : 0 < amount v T N s :=
  (half_pos ((h.enter hn (t:=0) (by rw [abs_zero]; linarith [h.size]) hs).lead_pos le_rfl)).trans_le (h.amount_lower v hn hs)
end Room

end Transmute

end RobustWave
