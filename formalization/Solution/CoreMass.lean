module

public import Solution.RadialWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Positive comparison integral, its polynomial lower bound, and a first moment identity from the actual radial ODE. -/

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

def density (d k : ℕ) (a s : ℝ) := amp d k s * exp (a-a*cosh s)
def mass (d k : ℕ) (a : ℝ) := ∫ s in Icc (0:ℝ) 1, density d k a s

theorem density_int (d k : ℕ) (a : ℝ) : IntegrableOn (density d k a) (Icc (0:ℝ) 1) :=
  (show Continuous (density d k a) by unfold density amp; fun_prop).continuousOn.integrableOn_compact
    isCompact_Icc

theorem density_pos (d k : ℕ) (a : ℝ) (hs : 0 ≤ s) : 0 ≤ density d k a s :=
  mul_nonneg (mul_nonneg (pow_nonneg (sinh_nonneg_iff.mpr hs) _)
    (pow_nonneg (cosh_pos s).le _)) (exp_pos _).le

theorem mass_nonneg (d k : ℕ) (a : ℝ) : 0 ≤ mass d k a :=
  setIntegral_nonneg measurableSet_Icc (fun _ h ↦ density_pos _ _ _ h.1)

theorem cosh_inc (hs : s ∈ Icc (0:ℝ) 1) : cosh s ≤ cosh 1 :=
  cosh_le_cosh.mpr (by rw [abs_of_nonneg hs.1,abs_one]; exact hs.2)

theorem compare (d k : ℕ) (a : ℝ) : mass d k a ≤ cosh 1 ^ k * mass d 0 a := by
  unfold mass
  rw [← integral_const_mul]
  apply setIntegral_mono_on (density_int ..) ((density_int ..).const_mul _) measurableSet_Icc
  intro s hs
  have hh := pow_le_pow_left₀ (cosh_pos s).le (cosh_inc hs) k
  have ht := mul_le_mul_of_nonneg_right hh (density_pos d 0 a hs.1)
  simpa only [density,amp,pow_zero,one_mul,mul_left_comm,mul_comm,mul_assoc] using ht

theorem mass_bound (d : ℕ) (ha : 0 ≤ a) : mass d 0 a ≤ sinh 1 ^ (d-1) := by
  have he : mass d 0 a ≤ ∫ _s in Icc (0:ℝ) 1, sinh 1 ^ (d-1) := by
    apply setIntegral_mono_on (density_int ..) (integrableOn_const
      (isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
    intro s hs
    simp only [density,amp,pow_zero,mul_one]
    apply (mul_le_of_le_one_right (pow_nonneg (sinh_nonneg_iff.mpr hs.1) _)
      (exp_le_one_iff.mpr (by nlinarith [one_le_cosh s] : a-a*cosh s ≤ 0))).trans
    exact pow_le_pow_left₀ (sinh_nonneg_iff.mpr hs.1) (sinh_le_sinh.mpr hs.2) _
  simpa [setIntegral_const] using he

theorem cosine_step (hs : s ∈ Icc (0:ℝ) 1) : cosh s - 1 ≤ sinh 1 * s := by
  rcases hs.1.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope cosh sinh h continuous_cosh.continuousOn
    (fun x _ ↦ hasDerivAt_cosh x)
  rw [cosh_zero,sub_zero,eq_div_iff h.ne'] at he
  exact he.ge.trans (mul_le_mul_of_nonneg_right (sinh_le_sinh.mpr (hx.2.le.trans hs.2)) hs.1)

theorem lower (hd : 1 ≤ d) (ha : 1 ≤ a) :
    (1/(2*a))^d * exp (-sinh 1) ≤ mass d 0 a := by
  have ha' := zero_lt_one.trans_le ha
  let l := 1/(2*a)
  have hl : 0 < l := by unfold l; positivity
  have h₁ : 2*l ≤ 1 := by
    rw [show 2*l = 1/a by unfold l; ring]
    exact (div_le_one ha').mpr ha
  have hh : Icc l (2*l) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hl.le h₁
  have ht := setIntegral_mono_set (density_int d 0 a)
    ((ae_restrict_mem measurableSet_Icc).mono (fun s hs ↦ density_pos d 0 a hs.1))
    (Filter.Eventually.of_forall (show ∀ s, s ∈ Icc l (2*l) → s ∈ Icc (0:ℝ) 1 from fun _ ↦ @hh _))
  apply le_trans _ ht
  calc
    _ = ∫ _s in Icc l (2*l), l^(d-1) * exp (-sinh 1) := by
      change l^d * _ = _
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul,
        show 2*l-l = l by ring,← mul_assoc,← pow_succ',Nat.sub_add_cancel hd]
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
        ((density_int d 0 a).mono_set hh) measurableSet_Icc
      intro s hs
      have hsl := (hh hs).1
      simp only [density,amp,pow_zero,mul_one]
      apply mul_le_mul (pow_le_pow_left₀ hl.le (hs.1.trans (self_le_sinh_iff.mpr hsl)) _)
        (exp_le_exp.mpr ?_) (exp_pos _).le (pow_nonneg (sinh_nonneg_iff.mpr hsl) _)
      have hs' : a*s ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left hs.2 ha'.le
        rwa [show a*(2*l) = 1 by unfold l; field_simp] at hm
      linarith [mul_le_mul_of_nonneg_left (cosine_step (hh hs)) ha'.le,
        mul_le_mul_of_nonneg_left hs' (sinh_nonneg_iff.mpr zero_le_one)]

theorem radial_real (d k : ℕ) (a : ℝ) :
    radial d k a a = (mass d k a : ℂ) := by
  unfold radial mass
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  simp only [part,density,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_sub]

theorem first_moment (hd : 1 ≤ d) (a : ℝ) :
    a * (mass d 2 a - mass d 0 a) ≤ (d:ℝ)*cosh 1 * mass d 0 a := by
  have hh := radial_ode hd a a
  simp only [radial_real,endpoint] at hh
  have hr : (d:ℝ) * mass d 1 a - a * (mass d 2 a - mass d 0 a) =
      sinh 1 ^ d * exp (a-a*cosh 1) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
      Complex.ofReal_exp] using hh
  have hc := compare d 1 a
  rw [pow_one] at hc
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (pow_nonneg (sinh_nonneg_iff.mpr zero_le_one) d) (exp_pos (a-a*cosh 1)).le]

end Kernel
end StarFront

end RobustWave
