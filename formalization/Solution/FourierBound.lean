module

public import Solution.Spectrum

/-! A common nonnegative integrable majorant for the square of every localized Fourier coefficient. The localization parameter may be chosen separately at each frequency. -/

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

section
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {w q : Y → ℝ} {h : Y → ℂ} {C : ℝ}

theorem weight_pair (hw : Integrable w μ) (hm : Measurable q)
    (hp : ∀ᵐ y ∂μ, 0 ≤ w y) (hq : Integrable (fun y ↦ w y * q y ^ 2) μ)
    (hC : 0 ≤ C) (he : ∀ᵐ y ∂μ, ‖h y‖ ≤ C * w y * q y) :
    ‖∫ y, h y ∂μ‖^2 ≤ C ^ 2 * (∫ y, w y ∂μ) * ∫ y, w y * q y ^ 2 ∂μ := by
  let u y := Real.sqrt (w y)
  let v y := u y * q y
  have hu : AEStronglyMeasurable u μ := Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hv : AEStronglyMeasurable v μ := hu.mul hm.aestronglyMeasurable
  have hu' : (fun y ↦ ‖u y‖^2) =ᵐ[μ] w := by
    filter_upwards [hp] with y hy
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt hy]
  have hv' : (fun y ↦ ‖v y‖^2) =ᵐ[μ] fun y ↦ w y * q y^2 := by
    filter_upwards [hu'] with y hy
    rw [show v y = u y * q y from rfl,norm_mul,mul_pow,hy,Real.norm_eq_abs,sq_abs]
  have h1 := (memLp_two_iff_integrable_sq_norm hu).mpr (hw.congr hu'.symm)
  have h2 := (memLp_two_iff_integrable_sq_norm hv).mpr (hq.congr hv'.symm)
  have hh : ‖∫ y, h y ∂μ‖ ≤ C*(l2 μ u * l2 μ v) := by
    refine le_trans (b := ∫ y, C * (u y * v y) ∂μ)
      (norm_integral_le_of_norm_le ((h1.integrable_mul h2).const_mul C) ?_) ?_
    · filter_upwards [he,hp] with y hy hy'
      change ‖h y‖ ≤ C * (u y * (u y * q y))
      rw [← mul_assoc (u y),← sq,show u y ^2 = w y from Real.sq_sqrt hy',← mul_assoc]
      exact hy
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_integral_mul_le_l2 h1 h2)) hC
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
  rw [mul_pow,mul_pow,l2_sq h1,l2_sq h2,integral_congr_ae hu',integral_congr_ae hv',mul_assoc]

end

def env (f : Vec d → ℂ) (ξ : Vec d) :=
  ∫ η, weight η * ‖𝓕 f (ξ-η)‖^2

def budget (d : ℕ) := ∫ η : Vec d, weight η

theorem budget_nonneg (d : ℕ) : 0 ≤ budget d :=
  integral_nonneg fun _ ↦ (weight_pos _).le

theorem env_nonneg (f : Vec d → ℂ) (ξ : Vec d) : 0 ≤ env f ξ :=
  integral_nonneg fun η ↦ mul_nonneg (weight_pos η).le (sq_nonneg _)

theorem Slice.env_int (hf : Slice f) (ξ : Vec d) :
    Integrable (fun η ↦ weight η * ‖𝓕 f (ξ-η)‖^2) := by
  refine ((weight_int d).mul_const ((∫ x, ‖f x‖)^2)).mono'
    ((weight_cont d).mul ((hf.transform_cont.comp
      ((continuous_const (y := ξ)).sub continuous_id)).norm.pow 2)).aestronglyMeasurable ?_
  filter_upwards with η
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (Real.norm_fourier_le_integral_norm _ _) 2) (weight_pos _).le

theorem Slice.majorize (hf : Slice f) (hg : Slice g) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ ξ, ‖𝓕 g ξ‖ ≤ C*weight ξ) (ξ : Vec d) :
    ‖𝓕 (g*f) ξ‖^2 ≤ C ^ 2 * budget d * env f ξ := by
  rw [hf.convolution hg]
  refine weight_pair (w := weight) (q := fun η ↦ ‖𝓕 f (ξ-η)‖) (weight_int d)
    (hf.transform_cont.measurable.comp (measurable_const.sub measurable_id)).norm
    (Eventually.of_forall fun η ↦ (weight_pos η).le) (hf.env_int ξ) hC ?_
  filter_upwards with η
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

end Aperture

end RobustWave
