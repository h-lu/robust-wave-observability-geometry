module

public import Solution.PatchParam

/-! Determinants of the two induced metrics, including the conormal factor. Work directly with the frozen Gram matrices. -/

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

open scoped Matrix Matrix.Norms.Operator
theorem gram_entry (hy : y ∈ P.e.source) (i j : Fin (m+1)) :
    gram B P.ψ y i j =
      gForm B P.p (P.e y) (fderiv ℝ P.e y (axis i)) (fderiv ℝ P.e y (axis j)) := by
  have hd := mfderiv_comp y
    ((chart_inv_smooth (P.to_chart hy)).mdifferentiableAt (by simp))
    ((P.regE y hy).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  rw [gForm_apply,metric,gram_form]
  change B.g.inner _ (mfderiv Iₘ Iₘ (P.c.symm ∘ P.e) y _) (mfderiv Iₘ Iₘ (P.c.symm ∘ P.e) y _) = _
  rw [hd]
  rfl

theorem gram_matrix (hy : y ∈ P.e.source) :
    gram B P.ψ y = (jacRows P.e y * metric B P.p (P.e y)) * (jacRows P.e y)ᵀ := by
  ext i j
  rw [P.gram_entry hy,gForm_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,jacRows,Matrix.of_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem gram_det (hy : y ∈ P.e.source) :
    (gram B P.ψ y).det = (jacRows P.e y).det ^ 2 * (metric B P.p (P.e y)).det := by
  rw [P.gram_matrix hy,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem jac_ne (hy : y ∈ P.e.source) : (jacRows P.e y).det ≠ 0 := by
  have hh := (gram_pos B (P.immersion hy)).det_pos
  intro he
  rw [P.gram_det hy,he,zero_pow (by simp),zero_mul] at hh
  exact (lt_irrefl _ hh)

theorem volume_factor (hy : y ∈ P.e.source) :
    areaFactor B P.ψ y = |(jacRows P.e y).det| * density B P.p (P.e y) := by
  rw [areaFactor,P.gram_det hy,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem edge_matrix (hw : w ∈ P.edgeSet) :
    gram B P.edge w = (gram B P.ψ (wallIn m w)).submatrix Fin.succ Fin.succ := by
  ext i j
  unfold gram
  simp only [Matrix.submatrix_apply,Matrix.of_apply,P.edge_deriv hw,mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  change B.g.inner _ (mfderiv Iₘ Iₘ P.ψ (wallIn m w) (wallIn m (axis i)))
    (mfderiv Iₘ Iₘ P.ψ (wallIn m w) (wallIn m (axis j))) = _
  rw [wallIn_axis,wallIn_axis]
  rfl

theorem gram_pair (hy : y ∈ P.e.source) (i : Fin (m+1)) (v : V) :
    ∑ j, gram B P.ψ y i j * v j =
      gForm B P.p (P.e y) (fderiv ℝ P.e y (axis i)) (fderiv ℝ P.e y v) := by
  conv_rhs => rw [← sum_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,P.gram_entry hy,mul_comm]

theorem conormal_cofactor (hy : y ∈ P.e.source) :
    (gram B P.ψ y).adjugate 0 0 =
      (gram B P.ψ y).det * fderiv ℝ P.ρ (P.e y)
        (sharp B P.p (P.e y) (fderiv ℝ P.ρ (P.e y))) := by
  let G := gram B P.ψ y
  let l := fderiv ℝ P.ρ (P.e y)
  obtain ⟨v,hv⟩ := (P.bij hy).2 (sharp B P.p (P.e y) l)
  have h (i : Fin (m+1)) : ∑ j, G i j * v j = -axis i 0 := by
    rw [show G = _ from (rfl : G = gram B P.ψ y),P.gram_pair hy,hv,gForm_symm,
      sharp_apply B (P.to_chart hy)]
    exact P.coord_deriv hy (axis i)
  have he : ∑ i, G.adjugate 0 i * (∑ j, G i j * v j) = G.det * v 0 := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,← Matrix.mul_apply,Matrix.adjugate_mul]
    simp [Matrix.smul_apply,Matrix.one_apply]
  simp_rw [h] at he
  simp [axis,mul_ite] at he
  change G.adjugate 0 0 = G.det * l (sharp B P.p (P.e y) l)
  rw [← hv,show l _ = -v 0 from P.coord_deriv hy v,mul_neg]
  exact neg_eq_iff_eq_neg.mp he

theorem edge_det (hw : w ∈ P.edgeSet) :
    (gram B P.edge w).det =
      (gram B P.ψ (wallIn m w)).det * fderiv ℝ P.ρ (P.e (wallIn m w))
        (sharp B P.p (P.e (wallIn m w)) (fderiv ℝ P.ρ (P.e (wallIn m w)))) := by
  rw [← P.conormal_cofactor hw,P.edge_matrix hw,Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_zero]

end Patch

end RobustWave
