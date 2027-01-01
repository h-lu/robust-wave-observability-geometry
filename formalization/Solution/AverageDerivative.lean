module

public import Solution.PhysicalBeam

/-! Smooth dependence of the transverse integral and differentiation under its sign. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Divide

open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v u : E} {s : ℝ} {F : E × ℝ → ℝ} {f g : E → ℝ}
    {m n : ℕ} {l : E →L[ℝ] ℝ}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞


def av (F : E × ℝ → ℝ) (x : E) := ∫ t in Ioc (0:ℝ) 1, F (x,t)

theorem av_reg (h : Sm F) : Sm (av F) :=
  contDiffOn_univ.mp (ContDiffOn.parametric_integral (f:=fun x t ↦ F (x,t))
    isOpen_univ isCompact_Icc Ioc_subset_Icc_self h.contDiffOn (by simp))

theorem av_df (h : Sm F) (v : E) :
    δ v (av F) = av (δ (v,0) F) := by
  funext x
  have ha := hasFDerivAt_integral_of_contDiffOn (𝕜:=ℝ) (μ:=volume)
    (f:=fun x t ↦ F (x,t)) (x₀:=x) univ_mem
    (isCompact_Icc (a:=(0:ℝ)) (b:=1)) (by simp) Ioc_subset_Icc_self
    (h.of_le (by simp)).contDiffOn
  have he (t : ℝ) : fderiv ℝ (fun y ↦ F (y,t)) x =
      (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    ((h.differentiable (by simp) (x,t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) x t)).fderiv
  rw [δ,show fderiv ℝ (av F) x = _ from ha.fderiv]
  simp only [he]
  rw [ContinuousLinearMap.integral_apply]
  · rfl
  · have hs : Sm (fun t ↦ (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      ((h.fderiv_right (m:=∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_comp
        contDiff_const
    exact (hs.continuous.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem av_bound (h : Sm F) (x : E) :
    ∃ s ∈ Icc (0:ℝ) 1, |av F x| ≤ |F (x,s)| := by
  obtain ⟨s,hs,hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (f:=fun t ↦ ‖F (x,t)‖) (h.continuous.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
  refine ⟨s,hs,?_⟩
  have hi := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun t ↦ F (x,t))
    (s:=Ioc (0:ℝ) 1) (by simp) (C:=‖F (x,s)‖) fun t ht ↦ hb (Ioc_subset_Icc_self ht)
  simpa [av,Measure.real] using hi

end Rays.Divide

end RobustWave
