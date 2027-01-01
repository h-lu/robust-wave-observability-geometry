module

public import Solution.FourierBound

/-! Fubini and spatial Plancherel for the common Fourier majorant. All integrals use the original Lebesgue normalization. -/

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

theorem swap_nonneg {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [SFinite μ] [SFinite ν]
    (F : Y × Z → ℝ) (hF : AEStronglyMeasurable F (μ.prod ν))
    (hp : ∀ z, 0 ≤ F z)
    {g : Z → ℝ} (hg : Integrable g ν)
    (hh : ∀ᵐ z ∂ν, Integrable (fun y ↦ F (y,z)) μ ∧ (∫ y, F (y,z) ∂μ) = g z) :
    Integrable (fun y ↦ ∫ z, F (y,z) ∂ν) μ ∧
      (∫ y, ∫ z, F (y,z) ∂ν ∂μ) = ∫ z, g z ∂ν := by
  have hi : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff' hF).mpr ⟨hh.mono fun _ h ↦ h.1,hg.congr ?_⟩
    filter_upwards [hh] with z hz
    simp only [Real.norm_of_nonneg (hp _),hz.2]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod F hi,integral_prod_symm _ hi]
  exact integral_congr_ae (hh.mono fun _ h ↦ h.2)

theorem Slice.env_budget (hf : Slice f) :
    Integrable (env f) ∧ (∫ ξ, env f ξ) = budget d * ∫ x, ‖f x‖^2 := by
  let F (p : Vec d × Vec d) := weight p.2 * ‖𝓕 f (p.1-p.2)‖^2
  have hF : Continuous F := ((weight_cont _).comp continuous_snd).mul
    ((hf.transform_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2)
  unfold budget
  rw [← integral_mul_const]
  apply swap_nonneg F hF.aestronglyMeasurable
    (fun z ↦ mul_nonneg (weight_pos _).le (sq_nonneg _)) ((weight_int d).mul_const _)
  filter_upwards with η
  let T := MeasurableEquiv.addRight (-η)
  have hT : MeasurePreserving T volume volume := measurePreserving_add_right _ _
  have h₁ := hT.integrable_comp_of_integrable hf.transform_sq
  have h₂ := hT.integral_comp T.measurableEmbedding (fun ξ ↦ ‖𝓕 f ξ‖^2)
  change Integrable (fun ξ ↦ weight η * ‖𝓕 f (ξ-η)‖^2) ∧
    (∫ ξ, weight η * ‖𝓕 f (ξ-η)‖^2) = _
  simp only [sub_eq_add_neg]
  refine ⟨h₁.const_mul _,?_⟩
  rw [integral_const_mul,← hf.plancherel]
  exact congrArg (weight η * ·) h₂

theorem Slice.env_cont (hf : Slice f) : Continuous (env f) := by
  let F (ξ η : Vec d) := weight η * ‖𝓕 f (ξ-η)‖^2
  refine continuous_of_dominated (F := F) (bound := fun η ↦ weight η * (∫ x, ‖f x‖)^2)
    (fun ξ ↦ (hf.env_int ξ).aestronglyMeasurable) ?_
    ((weight_int d).mul_const _) ?_
  · intro ξ
    filter_upwards with η
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (Real.norm_fourier_le_integral_norm _ _) 2) (weight_pos _).le
  filter_upwards with η
  exact continuous_const.mul ((hf.transform_cont.comp
    (continuous_id.sub continuous_const)).norm.pow 2)

end Aperture

end RobustWave
