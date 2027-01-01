module

public import Solution.SpatialGrad
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Matrix.Normed

/-! Smoothness and Jacobi derivative of the Riemannian volume density. Matrix inverse and determinant calculus from the pinned Tau Ceti release. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}

open scoped Matrix Matrix.Norms.Operator

def density (B : Body d X) (p : X) (y : Vec d) := Real.sqrt (metric B p y).det

def entry (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp
    (Matrix.ofContinuousLinearEquiv ℝ).symm.toContinuousLinearMap)

@[simp] theorem entry_apply (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) : entry i j A = A i j := by
  change ((Matrix.ofContinuousLinearEquiv ℝ).symm A) i j = A i j
  rw [Matrix.coe_ofContinuousLinearEquiv_symm]
  rfl

theorem Admissible.chartMatrix_smooth (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (metric B p) y := by
  have h : ContDiffAt ℝ ∞ (fun z i j ↦ metric B p z i j) y :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hB.metric_smooth hy i j
  simpa only [Matrix.coe_ofContinuousLinearEquiv] using! (Matrix.ofContinuousLinearEquiv ℝ (m := Fin d) (n := Fin d) (α := ℝ)).contDiff.contDiffAt.comp y h

theorem Admissible.chartMatrix_deriv (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v : Vec d) (i j : Fin d) :
    fderiv ℝ (metric B p) y v i j = fderiv ℝ (fun z ↦ metric B p z i j) y v := by
  have h := (hB.chartMatrix_smooth hy).differentiableAt (by simp)
  have he := (DFunLike.congr_fun ((entry i j).hasFDerivAt.comp y h.hasFDerivAt).fderiv v).symm
  change entry i j (fderiv ℝ (metric B p) y v) = _ at he
  simpa only [Function.comp_def,entry_apply] using! he

variable [IsManifold (Iₑ d) ∞ X]

theorem density_pos (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target) :
    0 < density B p y := Real.sqrt_pos.mpr (metric_pos B hy).det_pos
theorem Admissible.inverse_smooth (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (i j : Fin d) : ContDiffAt ℝ ∞ (fun z ↦ (metric B p z)⁻¹ i j) y := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (metric_pos B hy).det_pos.ne')
  have h := (hB.chartMatrix_smooth hy).inverse hu
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  have he : (fun z ↦ (Ring.inverse (metric B p z)) i j) = entry i j ∘
      (fun z ↦ Ring.inverse (metric B p z)) := funext fun z ↦ (entry_apply i j _).symm
  rw [he]
  exact (entry i j).contDiff.contDiffAt.comp y h

theorem Admissible.density_smooth (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (density B p) y :=
  (Matrix.contDiff_det.contDiffAt.comp y (hB.chartMatrix_smooth hy)).sqrt
    (metric_pos B hy).det_pos.ne'

theorem Admissible.det_deriv (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v : Vec d) :
    fderiv ℝ (fun z ↦ (metric B p z).det) y v =
      (metric B p y).det * ∑ i, ∑ j, (metric B p y)⁻¹ i j *
        fderiv ℝ (fun z ↦ metric B p z j i) y v := by
  have h := (hB.chartMatrix_smooth hy).differentiableAt (by simp)
  rw [show (fun z ↦ (metric B p z).det) = Matrix.det ∘ metric B p from rfl,
    fderiv_comp _ (Matrix.differentiable_det _) h,ContinuousLinearMap.comp_apply]
  refine (Matrix.fderiv_det_apply (isUnit_iff_ne_zero.mpr (metric_pos B hy).det_pos.ne') _).trans ?_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (_ * ·) (hB.chartMatrix_deriv hy v j i))

theorem Admissible.density_deriv (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v : Vec d) :
    fderiv ℝ (density B p) y v =
      density B p y / 2 * ∑ i, ∑ j, (metric B p y)⁻¹ i j *
        fderiv ℝ (fun z ↦ metric B p z j i) y v := by
  have hp := (metric_pos B hy).det_pos
  have h := (Matrix.differentiable_det _).comp y
    ((hB.chartMatrix_smooth hy).differentiableAt (by simp))
  unfold density
  have hs := ((Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt y h.hasFDerivAt).fderiv
  rw [show (fun y ↦ Real.sqrt (metric B p y).det) =
    Real.sqrt ∘ Matrix.det ∘ metric B p from rfl,hs,smul_apply,smul_eq_mul,
    Function.comp_def,hB.det_deriv hy]
  have h₀ := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]

end RobustWave
