module

public import Solution.PieceIntegral
public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-! Coordinate coefficients of the Dirichlet form in a flattened patch. Covectors of the inverse chart convert Euclidean gradients back to the preferred coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))

namespace Patch
variable (P : Patch B) {y : Vec (m+1)} {w : Vec m}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti.PDE
open scoped Matrix
variable {a g : X → ℝ} {z : Vec (m+1)}

def coordInv (i : Fin (m+1)) (z : V) := P.e.symm z i

def coeff (y : V) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of fun i j ↦ areaFactor B P.ψ y *
    fderiv ℝ (P.coordInv i) (P.e y) (chartGrad B P.p (P.coordInv j) (P.e y))

def pullCov (y : V) (ξ : V) :=
  (innerSL ℝ ξ).comp (fderiv ℝ P.e.symm (P.e y))

omit [IsManifold Iₘ ∞ X] in
theorem coordInv_reg (hz : z ∈ P.e.target) (i : Fin (m+1)) :
    ContDiffAt ℝ ∞ (P.coordInv i) z :=
  (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt.comp z (P.regS _ hz)

omit [IsManifold Iₘ ∞ X] in
theorem coordInv_deriv (hz : z ∈ P.e.target) (i : Fin (m+1)) (v : V) :
    fderiv ℝ (P.coordInv i) z v = fderiv ℝ P.e.symm z v i := by
  let L := EuclideanSpace.proj i (𝕜 := ℝ)
  change fderiv ℝ (L ∘ P.e.symm) z v = _
  rw [fderiv_comp _ L.differentiableAt ((P.regS _ hz).differentiableAt (by simp)),L.fderiv]
  rfl

theorem factor_reg (hB : Admissible B) (hy : y ∈ P.e.source) :
    ContDiffAt ℝ ∞ (areaFactor B P.ψ) y := by
  have hh := (contDiffAt_const.congr_of_eventuallyEq (P.orient_const hy)).mul (P.jac_reg hy)
  refine (hh.mul ((hB.density_smooth (P.to_chart hy)).comp y
    (P.regE y hy))).congr_of_eventuallyEq ?_
  filter_upwards [P.e.open_source.mem_nhds hy] with y' hy'
  exact (P.volume_factor hy').trans (congrArg (· * _) (P.orient_det y').symm)

theorem coeff_reg (hB : Admissible B) (hy : y ∈ P.e.source) (i j : Fin (m+1)) :
    ContDiffAt ℝ ∞ (fun z ↦ P.coeff z i j) y := by
  have hi := (P.coordInv_reg (P.e.map_source hy) i).fderiv_right (m := ∞) (by simp)
  have hj := hB.grad_reg (P.to_chart hy) (P.coordInv_reg (P.e.map_source hy) j)
  exact (P.factor_reg hB hy).mul ((hi.clm_apply hj).comp y (P.regE _ hy))

omit [IsManifold Iₘ ∞ X] in
theorem pullCov_apply (hy : y ∈ P.e.source) (ξ v : V) :
    P.pullCov y ξ v = ∑ i, ξ i * fderiv ℝ (P.coordInv i) (P.e y) v := by
  rw [pullCov,ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_comm,
    PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [P.coordInv_deriv (P.e.map_source hy)]; simp

omit [IsManifold Iₘ ∞ X] in
theorem deriv_right (hy : y ∈ P.e.source) (v : V) :
    fderiv ℝ P.e.symm (P.e y) (fderiv ℝ P.e y v) = v := by
  have h : P.e.symm ∘ P.e =ᶠ[𝓝 y] id :=
    by filter_upwards [P.e.open_source.mem_nhds hy] with _ hz using P.e.left_inv hz
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y ((P.regS _ (P.e.map_source hy)).differentiableAt (by simp))
    ((P.regE _ hy).differentiableAt (by simp)),fderiv_id] at he
  exact DFunLike.congr_fun he v

omit [IsManifold Iₘ ∞ X] in
theorem pullCov_nonzero (hy : y ∈ P.e.source) {ξ : V} (hξ : ξ ≠ 0) :
    P.pullCov y ξ ≠ 0 := by
  intro he
  have h := DFunLike.congr_fun he (fderiv ℝ P.e y ξ)
  rw [pullCov,ContinuousLinearMap.comp_apply,P.deriv_right hy,innerSL_apply_apply,zero_apply] at h
  exact hξ (inner_self_eq_zero.mp h)

theorem coeff_apply (hy : y ∈ P.e.source) (ξ η : V) :
    matrixBilinearForm (P.coeff y) ξ η =
      areaFactor B P.ψ y * P.pullCov y ξ (sharp B P.p (P.e y) (P.pullCov y η)) := by
  rw [matrixBilinearForm_apply,P.pullCov_apply hy]
  simp only [dotProduct,Matrix.mulVec,coeff,Matrix.of_apply,chartGrad,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dual_symm B (P.to_chart hy) _ (P.pullCov y η),P.pullCov_apply hy]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dual_symm B (P.to_chart hy) (fderiv ℝ (P.coordInv j) _)]
  ring

theorem coeff_pos (hy : y ∈ P.e.source) {ξ : V} (hξ : ξ ≠ 0) :
    0 < matrixBilinearForm (P.coeff y) ξ ξ := by
  rw [P.coeff_apply hy]
  exact mul_pos (Real.sqrt_pos.mpr (gram_pos B (P.immersion hy)).det_pos)
    (sharp_pos B (P.to_chart hy) (P.pullCov_nonzero hy hξ))

end Patch

end RobustWave
