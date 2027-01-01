module

public import Solution.UniformFourier

/-! Schwartz inversion and Plancherel for smooth compact spatial slices, in the normalization of the real inner product Fourier transform. -/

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

structure Slice (f : Vec d → ℂ) : Prop where
  reg : Sm f
  supp : HasCompactSupport f

def osc (ξ x : Vec d) : ℂ := Complex.exp ((↑(-2 * π * ⟪x,ξ⟫) * Complex.I))

theorem osc_reg (ξ : Vec d) : Sm (osc ξ) := by
  have h : Sm (fun x ↦ -2 * π * ⟪x,ξ⟫) := contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

theorem osc_norm (ξ x : Vec d) : ‖osc ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_fourier (f : Vec d → ℂ) (ξ : Vec d) :
    𝓕 f ξ = ∫ x, osc ξ x * f x := by
  rw [Real.fourier_eq']
  simp only [osc,smul_eq_mul]

theorem osc_shift (f : Vec d → ℂ) (ξ η : Vec d) :
    𝓕⁻ (osc ξ * f) η = 𝓕 f (ξ-η) := by
  rw [Real.fourierInv_eq,osc_fourier]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Circle.smul_def,Real.fourierChar_apply,Pi.mul_apply,osc,smul_eq_mul,
    ← mul_assoc,← Complex.exp_add,inner_sub_right]
  push_cast
  ring_nf

namespace Slice

def schwartz (hf : Slice f) := hf.supp.toSchwartzMap hf.reg

theorem integrable (hf : Slice f) : Integrable f :=
  hf.reg.continuous.integrable_of_hasCompactSupport hf.supp

theorem square (hf : Slice f) : Integrable (fun x ↦ ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hf.integrable.aestronglyMeasurable).mp (hf.schwartz.memLp 2 (volume : Measure (Vec d)))

theorem transform_sq (hf : Slice f) : Integrable (fun ξ ↦ ‖𝓕 f ξ‖^2) := by
  have hh := (𝓕 hf.schwartz).memLp 2 (volume : Measure (Vec d))
  exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh

theorem transform_cont (hf : Slice f) : Continuous (𝓕 f) := (𝓕 hf.schwartz).continuous

theorem plancherel (hf : Slice f) : (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 :=
  SchwartzMap.integral_norm_sq_fourier hf.schwartz

theorem convolution (hf : Slice f) (hg : Slice g) (ξ : Vec d) :
    𝓕 (g*f) ξ = ∫ η, 𝓕 g η * 𝓕 f (ξ-η) := by
  have ho : Slice (osc ξ * f) := ⟨(osc_reg _).mul hf.reg,hf.supp.mul_left⟩
  have hh := SchwartzMap.integral_fourierInv_mul_eq (𝓕 hg.schwartz) ho.schwartz
  rw [FourierTransform.fourierInv_fourier_eq] at hh
  simp only [SchwartzMap.fourierInv_coe,SchwartzMap.fourier_coe] at hh
  change (∫ x, g x * (osc ξ * f) x) = ∫ η, 𝓕 g η * 𝓕⁻ (osc ξ * f) η at hh
  simp only [osc_shift] at hh
  rw [← hh,osc_fourier]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
end Slice

end Aperture

end RobustWave
