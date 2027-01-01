module

public import Solution.Flat
public import Mathlib.Analysis.InnerProductSpace.NormDet

/-! The frozen density in Euclidean charts equals the metric Jacobian. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d k : ℕ}

theorem flat_gram (Ω : Set (Vec d)) (ψ : Vec k → Vec d) (y : Vec k) :
    gram (flat Ω) ψ y = Matrix.gram ℝ (fun i ↦ fderiv ℝ ψ y (axis i)) := by
  ext i j
  change ⟪mfderiv (𝓘(ℝ, Vec k)) (𝓘(ℝ, Vec d)) ψ y
    ((NormedSpace.fromTangentSpace y).symm (axis i)),
    mfderiv (𝓘(ℝ, Vec k)) (𝓘(ℝ, Vec d)) ψ y
    ((NormedSpace.fromTangentSpace y).symm (axis j))⟫ = _
  rw [mfderiv_eq_fderiv]
  rfl

theorem flat_gram_density (Ω : Set (Vec d)) (ψ : Vec k → Vec d) (y : Vec k) :
    Real.sqrt (gram (flat Ω) ψ y).det = (fderiv ℝ ψ y).normDet := by
  have hh := (fderiv ℝ ψ y).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin k) ℝ)
  simp only [EuclideanSpace.basisFun_apply, RCLike.ofReal_real_eq_id,id_eq] at hh
  rw [flat_gram]
  unfold axis
  change Real.sqrt _ = (fderiv ℝ ψ y).toLinearMap.normDet
  exact (congrArg Real.sqrt hh.symm).trans (Real.sqrt_sq (LinearMap.normDet_nonneg _))

theorem flat_immersion {ψ : Vec k → Vec d} {y : Vec k}
    (h : Function.Injective (mfderiv (𝓘(ℝ, Vec k)) (𝓘(ℝ, Vec d)) ψ y)) :
    Function.Injective (fderiv ℝ ψ y) := by
  rw [mfderiv_eq_fderiv] at h
  exact h

end RobustWave
