module

public import Solution.GermInverse

/-! A small linear lower error for a critical function nonnegative on a regular level set. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}

variable [CompleteSpace E] {f : E → F} {J : E → ℝ} {L : F →L[ℝ] E}

theorem straighten (hf : ∀ᶠ y in 𝓝 a, SmAt f y)
    (hl : ∀ v, fderiv ℝ f a (L v) = v) :
    ∃ Ψ g : E → E, SmAt Ψ a ∧ Reverses Ψ a g ∧
      ∀ y, fderiv ℝ f a (Ψ y) = f y := by
  let d := fderiv ℝ f a
  let Ψ := fun y ↦ y + L (f y - d y)
  have hd : ∀ᶠ y in 𝓝 a, SmAt Ψ y := hf.mono fun y hy ↦
    contDiffAt_id.add (L.contDiff.contDiffAt.comp y (hy.sub d.contDiff.contDiffAt))
  have he : HasFDerivAt Ψ (ContinuousLinearMap.id ℝ E) a := by
    have hh := (hasFDerivAt_id (𝕜:=ℝ) a).fun_add
      (L.hasFDerivAt.comp a ((hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.fun_sub
        d.hasFDerivAt))
    simpa only [Ψ,id,d,sub_self,ContinuousLinearMap.comp_zero,add_zero,Function.comp_def] using hh
  obtain ⟨g,hg⟩ := inverse hd (by rw [he.fderiv]; exact Function.bijective_id)
  refine ⟨Ψ,g,hd.self_of_nhds,hg,fun y ↦ ?_⟩
  unfold Ψ
  rw [map_add,hl]
  unfold d
  abel

theorem submersion_error (hf : ∀ᶠ y in 𝓝 a, SmAt f y)
    (h0 : f a = 0) (hl : ∀ v, fderiv ℝ f a (L v) = v)
    (hJ : SmAt J a) (hd : fderiv ℝ J a = 0)
    (hp : ∀ᶠ y in 𝓝 a, f y = 0 → 0 ≤ J y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 a, -(ε * ‖f y‖) ≤ J y := by
  obtain ⟨Ψ,g,hΨ,hg,he⟩ := straighten hf hl
  have hg₁ := hg.1.self_of_nhds.1
  have hJ' : SmAt J (g (Ψ a)) := hg.at_point.symm ▸ hJ
  have hd' : fderiv ℝ (J ∘ g) (Ψ a) = 0 := by
    rw [fderiv_comp _ (hJ'.differentiableAt (by simp)) (hg₁.differentiableAt (by simp)),
      hg.at_point,hd,ContinuousLinearMap.zero_comp]
  have hs := (hJ'.comp (Ψ a) hg₁).hasStrictFDerivAt
    (by rw [←hd']; exact ((hJ'.comp (Ψ a) hg₁).differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt (J ∘ g) (0 : E →L[ℝ] ℝ) (Ψ a)) (by simp)
  let r := ε / (‖L‖+1)
  have hr : 0 < r := by unfold r; positivity
  have ht : Tendsto (fun y ↦ Ψ y - L (f y)) (𝓝 a) (𝓝 (Ψ a)) := by
    simpa [h0,Function.comp_def] using
      hΨ.continuousAt.tendsto.sub ((L.continuous.continuousAt.comp hf.self_of_nhds.continuousAt).tendsto)
  have hu := hg₁.continuousAt.tendsto.comp ht
  rw [hg.at_point] at hu
  filter_upwards [hg.2,ht.eventually hg.1,hu.eventually hp,
    (hΨ.continuousAt.tendsto.prodMk_nhds ht).eventually (hs.isLittleO.def hr)]
    with y hy hy' hj hh
  have hZ : f (g (Ψ y - L (f y))) = 0 := by
    rw [←he,hy'.2,map_sub,he,hl,sub_self]
  have hv : 0 ≤ J (g (Ψ y - L (f y))) := hj hZ
  have hb : r * ‖L (f y)‖ ≤ ε * ‖f y‖ := by
    have hh := (L.le_opNorm (f y)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hh hr.le).trans ?_
    rw [←mul_assoc,show r * (‖L‖+1) = ε from div_mul_cancel₀ _ (by positivity)]
  simp only [Function.comp_apply,hy,zero_apply,sub_zero,sub_sub_cancel,Real.norm_eq_abs] at hh
  linarith only [(abs_le.mp hh).1,hv,hb]

end Rays

end RobustWave
