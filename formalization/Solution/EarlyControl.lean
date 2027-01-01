module

public import Solution.TimeTransform

/-! Elimination of the velocity by opposite null orientations and the full early displacement estimate after low-frequency absorption. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}


theorem both {x y : ℂ} {A : ℝ}
    (h : ‖y - (ρ : ℂ)*Complex.I*x‖^2 ≤ A)
    (h' : ‖y - ((-ρ : ℝ) : ℂ)*Complex.I*x‖^2 ≤ A) :
    ρ^2 * ‖x‖^2 ≤ A := by
  let a := y - (ρ : ℂ)*Complex.I*x
  let b := y - ((-ρ : ℝ) : ℂ)*Complex.I*x
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le b a) 2
  have he : b-a = (2:ℂ)*ρ*Complex.I*x := by
    unfold a b
    push_cast
    ring
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num,mul_pow,mul_pow,sq_abs] at h₀
  change ‖a‖^2 ≤ A at h
  change ‖b‖^2 ≤ A at h'
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem large_bound {r ρ X Y : ℝ} (hr : 0 < r) (hρ : r ≤ ρ) (hY : 0 ≤ Y)
    (h : ρ^2 * X ≤ (1+ρ^2) * Y) : X ≤ (1+(r^2)⁻¹)*Y := by
  have hs := pow_le_pow_left₀ hr.le hρ 2
  have h₁ : 1 ≤ ρ^2 * (r^2)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div (by positivity : 0 < r^2)).mpr hs
  apply le_of_mul_le_mul_left _ (show 0 < ρ^2 by linarith [sq_pos_of_pos hr])
  linarith [mul_le_mul_of_nonneg_right h₁ hY]

theorem orient (h : 0 < ‖ξ‖) : ∃ e ρ, aligned e ξ ρ ∧ aligned (-e) ξ (-ρ) ∧ ‖ξ‖ ≤ ρ := by
  let e := ‖ξ‖⁻¹ • ξ
  let ρ := 2*π*‖ξ‖
  have hu : ‖e‖ = 1 := by
    rw [show e = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']
  have hv : ρ • e = (2*π) • ξ := by
    unfold ρ e
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ h.ne',mul_one]
  exact ⟨e,ρ,⟨hu,hv⟩,⟨by rw [norm_neg,hu],by rw [neg_smul,smul_neg,neg_neg,hv]⟩,
    le_mul_of_one_le_left h.le (by linarith [Real.pi_gt_three])⟩

theorem early_control [Nontrivial (Vec d)] :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : ℝ × Vec d → ℂ, Sm u → ∀ t ∈ C.early,
      (∫ x, ‖localize C.χ u (t,x)‖^2) ≤ A * (mass (C.forcing u) b + mass (C.outside u) b) := by
  obtain ⟨r,hr⟩ := exists_radius (tsupport C.χ)
  obtain ⟨A,hA,ha⟩ := C.directional
  have hp := hr.1
  let H := (1+(r^2)⁻¹)*A
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨2*H*budget d,mul_nonneg (by positivity) (budget_nonneg _),?_⟩
  intro u hu t ht
  obtain ⟨hi,he,_⟩ := C.spectrum_budget hu
  have hh := ((C.localize_strip hu).slice t).absorb C.comp hr (off_loc _ _)
    (hi.const_mul H) (fun ξ ↦ mul_nonneg hH (C.energy_nn u ξ))
  suffices hh' : ∀ᵐ ξ, r ≤ ‖ξ‖ → ‖C.amp u t ξ‖^2 ≤ H*C.energy u ξ by
    specialize hh hh'
    rw [integral_const_mul,he] at hh
    exact hh.trans_eq (by ring)
  filter_upwards [ha u hu t ht] with ξ hξ
  intro hξ'
  obtain ⟨e,ρ,h₁,h₂,h₃⟩ := orient (hp.trans_le hξ')
  have hn := hξ (-e) (-ρ) h₂
  rw [neg_sq] at hn
  have hb := both (hξ e ρ h₁) hn
  rw [mul_comm A, mul_assoc] at hb
  rw [show H = _ from rfl,mul_assoc]
  exact large_bound hp (hξ'.trans h₃) (mul_nonneg hA (C.energy_nn u ξ)) hb

end Cut

end Aperture

end RobustWave
