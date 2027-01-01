module

public import Solution.KernelScale

/-! Uniform derivative control of the Euclidean massive field with the envelope as comparison. The exact endpoint residual is small through all fixed orders on the external-parameter filter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Lorentz.Repair Aperture
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R}
  {P : Track d (Vec d) W} {e j : ℤ} {c c' : Bool} {m : ℕ}
  {f g : ι → ℝ × Vec d → ℝ} {F G : ι → ℝ × Vec d → ℂ}
local notation "Sm" => ContDiff ℝ ∞

namespace Kernel
open Real
variable {p : Vec d} {T N : ι → ℝ} {M : ℝ}

theorem dominated {f g : ι → ℝ} (hf : Grade W e c f)
    (hg : ∀ᶠ i in R.l, |g i| ≤ |f i|) : Grade W e c g := by
  have hh : ∀ᶠ i in R.l, |normalized W e g i| ≤ |normalized W e f i| := by
    filter_upwards [hg] with i hi
    simp only [normalized,Pi.div_apply,abs_div]
    exact div_le_div_of_nonneg_right hi (abs_nonneg _)
  exact ⟨hf.poly.mono hh, fun h ↦ (hf.fast h).mono hh⟩

namespace Setup
variable (h : Setup p P M T N)
include h

theorem wave_value (hv : Grade W e c (fun i ↦ envelope p (T i) (N i) (P.atPt i))) (k : ℕ) :
    Grade W e c (sample P (fun i ↦ wave k p (T i) (N i))) := by
  have hh := hv.mul (Grade.const W (cosh 1 ^ k * sinh 1 ^ (d-1)))
  rw [add_zero,Bool.or_false] at hh
  apply dominated hh
  filter_upwards [h.patch] with i hi
  have hu := upper_basic d k (N i * (T i:ℂ)) (zero_le_one.trans hi.arg_ge_one)
  rw [carrier_norm] at hu
  unfold sample
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hu.trans (le_abs_self _)

theorem wave_bounds (hv : Grade W e c (fun i ↦ envelope p (T i) (N i) (P.atPt i))) (k : ℕ) :
    CJets P e c (fun i ↦ wave k p (T i) (N i)) := by
  intro m
  induction m generalizing k with
  | zero =>
    exact CBound.start (h.patch.mono fun _ hi ↦ wave_reg k p hi.Tpos _) (h.wave_value hv k)
  | succ m ih =>
    refine CBound.grow (h.patch.mono fun _ hi ↦ wave_reg k p hi.Tpos _) (h.wave_value hv k)
      fun v ↦ ?_
    have hp := h.phase.D (h.patch.mono fun _ hi ↦ distC_reg p hi.Tpos) v
    have hh := ((CJets.constant P h.mass).neg m).mul ((ih (k+1)).mul (hp m))
    rw [add_zero,zero_add,Bool.or_false,Bool.false_or] at hh
    apply hh.congr
    exact h.patch.mono fun _ hi ↦ (D_wave k p hi.Tpos _ v).symm

theorem core_bounds (hv : Grade W e c (fun i ↦ envelope p (T i) (N i) (P.atPt i))) :
    Jets P e c (fun i ↦ core p (T i) (N i)) := (h.wave_bounds hv 0).re

theorem endpoint_decay (ha : ∀ c : ℝ, 0 < c → Rapid R (fun i ↦ exp (-c * N i))) :
    Rapid R (fun i ↦ exp (-(cosh 1-1)*N i*(distC p (T i) (P.atPt i)).re)) := by
  have hc : 0 < cosh 1 - 1 := sub_pos.mpr (by simp)
  apply (ha _ hc).mono
  filter_upwards [h.patch] with i hi
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  have hg : 0 < (cosh 1-1)*N i := mul_pos hc hi.Npos
  linarith [mul_le_mul_of_nonneg_left hi.re_pos hg.le]

def coeff (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) :=
  (N * (T:ℂ)) - argument p T N w * (cosh 1:ℂ)

omit h in
theorem coeff_reg (p : Vec d) {t : ℝ} (ht : 0 < t) (n : ℝ) : Sm (coeff p t n) :=
  contDiff_const.sub ((contDiff_const.mul (distC_reg p ht)).mul contDiff_const)

theorem end_points (hv : Grade W e false (fun i ↦ envelope p (T i) (N i) (P.atPt i)))
    (ha : ∀ c : ℝ, 0 < c → Rapid R (fun i ↦ exp (-c * N i))) :
    CJets P e true (fun i w ↦ endpoint d (N i * (T i:ℂ)) (argument p (T i) (N i) w) 1) := by
  have hj : CJets P 0 false (fun i ↦ coeff p (T i) (N i)) :=
    ((CJets.constant P h.mass).mul (CJets.constant P h.shift)).sub
      (((CJets.constant P h.mass).mul h.phase).mul
        (CJets.fixed P (contDiff_const (c := (cosh 1:ℂ)))))
  have hq : Grade W 0 true (fun i ↦ exp (-(cosh 1-1)*N i*(distC p (T i) (P.atPt i)).re)) :=
    Grade.quick (by rw [normalized_zero]; exact h.endpoint_decay ha)
  have hs := hv.mul hq
  rw [add_zero,Bool.false_or] at hs
  have h₀ : Grade W e true (fun i ↦ exp (coeff p (T i) (N i) (P.atPt i)).re) := by
    apply hs.congr
    exact Eventually.of_forall fun i ↦ by
      rw [Pi.mul_apply,envelope,← exp_add]
      simp only [coeff,width,argument,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,zero_mul,sub_zero,exp_eq_exp]
      ring
  have hh := hj.exp (h.patch.mono fun _ hi ↦ coeff_reg p hi.Tpos _) h₀
  have he := (CJets.fixed P (contDiff_const (c := (sinh 1:ℂ)^d))).mul hh
  rw [zero_add,Bool.false_or] at he
  exact he

theorem error_bounds (hd : 1 ≤ d) (Ω : Set (Vec d))
    (hv : Grade W e false (fun i ↦ envelope p (T i) (N i) (P.atPt i)))
    (ha : ∀ c : ℝ, 0 < c → Rapid R (fun i ↦ exp (-c * N i))) :
    Jets P e true (fun i ↦ Lorentz.Repair.defect (flat Ω) (core p (T i) (N i))
      (fun _ ↦ (N i)^2)) := by
  have hh := ((CJets.constant P h.mass).neg.mul h.phase_inverse).mul (h.end_points hv ha)
  rw [zero_add,zero_add] at hh
  apply hh.re.congr
  filter_upwards [h.patch] with i hi
  exact EventuallyEq.of_eq (core_eq hd p hi.Tpos _ _).symm
end Setup

end Kernel

end StarFront

end RobustWave
