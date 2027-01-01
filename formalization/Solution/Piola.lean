module

public import Solution.SpatialRegular
public import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-! Pull back a vector density. The Jacobian convention uses rows for input directions. The cancellation comes from the verified adjugate identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {Φ Y : Vec d → Vec d} {y : Vec d}
open scoped Matrix Matrix.Norms.Operator

def jacRows (Φ : Vec d → Vec d) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ Φ x (axis i) j

def pullFlux (Φ Y : Vec d → Vec d) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (fun j ↦ ∑ i, (jacRows Φ x).adjugate i j * Y (Φ x) i)

theorem diff_entry {G : Vec d → Vec d} (h : DifferentiableAt ℝ G y) (j : Fin d) (v : Vec d) :
    fderiv ℝ (fun x ↦ G x j) y v = fderiv ℝ G y v j :=
  DFunLike.congr_fun (((EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v

theorem jacRows_diff (h : ContDiffAt ℝ 2 Φ y) (i j : Fin d) :
    DifferentiableAt ℝ (fun x ↦ jacRows Φ x i j) y :=
  (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).differentiableAt.comp y (c2_direction h (axis i)).differentiableAt

theorem jacRows_comm (h : ContDiffAt ℝ 2 Φ y) (i j k : Fin d) :
    fderiv ℝ (fun x ↦ jacRows Φ x j k) y (axis i) =
    fderiv ℝ (fun x ↦ jacRows Φ x i k) y (axis j) := by
  change fderiv ℝ (fun x ↦ fderiv ℝ Φ x (axis j) k) _ _ =
    fderiv ℝ (fun x ↦ fderiv ℝ Φ x (axis i) k) _ _
  rw [diff_entry (c2_direction h (axis j)).differentiableAt,
    diff_entry (c2_direction h (axis i)).differentiableAt,c2_second h,c2_second h,
    (h.isSymmSndFDerivAt (by norm_num)).eq]

theorem jacRows_adjugate (h : ContDiffAt ℝ 2 Φ y) (i : Fin d) :
    ∑ j, fderiv ℝ (fun x ↦ (jacRows Φ x).adjugate i j) y (axis j) = 0 :=
  Matrix.sum_fderiv_adjugate_eq_zero_of_comm _ _ _ (jacRows_diff h) (jacRows_comm h) i

theorem pullFlux_apply (Φ Y : Vec d → Vec d) (y : Vec d) (j : Fin d) :
    pullFlux Φ Y y j = ∑ i, (jacRows Φ y).adjugate i j * Y (Φ y) i := rfl

theorem adjugate_column (Φ : Vec d → Vec d) (y : Vec d) (i : Fin d) :
    ∑ j, (jacRows Φ y).adjugate i j • fderiv ℝ Φ y (axis j) =
      (jacRows Φ y).det • axis i := by
  ext k
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i k)
    (Matrix.adjugate_mul (jacRows Φ y))
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at h
  simpa [axis,jacRows,mul_ite,eq_comm] using h

theorem pullFlux_push (Φ Y : Vec d → Vec d) (y : Vec d) :
    fderiv ℝ Φ y (pullFlux Φ Y y) = (jacRows Φ y).det • Y (Φ y) := by
  conv_lhs => rw [← sum_axis (pullFlux Φ Y y)]
  conv_rhs => rw [← sum_axis (Y (Φ y))]
  simp only [map_sum,map_smul,pullFlux_apply,Finset.sum_smul]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_smul]
  simp_rw [smul_comm ((jacRows Φ y).adjugate i _) (Y (Φ y) i)]
  rw [← Finset.smul_sum,adjugate_column,smul_comm]

theorem coordSmooth {G : Vec d → Vec d} (hg : ContDiffAt ℝ ∞ G y) (i : Fin d) :
    ContDiffAt ℝ ∞ (fun z ↦ G z i) y := contDiffAt_euclidean.mp hg i

theorem jacRows_reg (h : ContDiffAt ℝ ∞ Φ y) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun z ↦ jacRows Φ z i j) y :=
  coordSmooth ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) j

theorem smooth_mat {A : Vec d → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z ↦ A z i j) y) : ContDiffAt ℝ ∞ A y := by
  have h' : ContDiffAt ℝ ∞ (fun z i j ↦ A z i j) y :=
    contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr (h i)
  simpa only [Matrix.coe_ofContinuousLinearEquiv] using!
    (Matrix.ofContinuousLinearEquiv ℝ (m := Fin d) (n := Fin d) (α := ℝ)).contDiff.contDiffAt.comp y h'

theorem adjugate_reg (h : ContDiffAt ℝ ∞ Φ y) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun z ↦ (jacRows Φ z).adjugate i j) y := by
  simp_rw [Matrix.adjugate_apply]
  apply Matrix.contDiff_det.contDiffAt.comp (f := fun z ↦ (jacRows Φ z).updateRow j (Pi.single i 1))
  apply smooth_mat
  intro k l
  by_cases he : k = j
  · simp only [Matrix.updateRow_apply,he,ite_true]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_apply,he,ite_false]
    exact jacRows_reg h _ _

theorem pullFlux_reg (hΦ : ContDiffAt ℝ ∞ Φ y) (hY : ContDiffAt ℝ ∞ Y (Φ y)) :
    ContDiffAt ℝ ∞ (pullFlux Φ Y) y :=
  contDiffAt_euclidean.mpr fun j ↦ ContDiffAt.sum (s := Finset.univ) fun i _ ↦
    (adjugate_reg hΦ i j).mul (coordSmooth (hY.comp y hΦ) i)

theorem pullFlux_diff (hΦ : ContDiffAt ℝ ∞ Φ y) (hY : ContDiffAt ℝ ∞ Y (Φ y)) (j : Fin d) :
    fderiv ℝ (pullFlux Φ Y) y (axis j) j = ∑ i,
      (fderiv ℝ (fun z ↦ (jacRows Φ z).adjugate i j) y (axis j) * Y (Φ y) i +
      (jacRows Φ y).adjugate i j * fderiv ℝ (fun w ↦ Y w i) (Φ y) (fderiv ℝ Φ y (axis j))) := by
  have h (i : Fin d) := (adjugate_reg hΦ i j).differentiableAt (by simp)
  have hg (i : Fin d) := (coordSmooth hY i).differentiableAt (by simp)
  have h₁ := hΦ.differentiableAt (by simp)
  have hf (i : Fin d) := (h i).hasFDerivAt.fun_mul ((hg i).hasFDerivAt.comp y h₁.hasFDerivAt)
  rw [← diff_entry ((pullFlux_reg hΦ hY).differentiableAt (by simp))]
  simp_rw [pullFlux_apply]
  have he := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hf i)
  simp only [Function.comp_def] at he
  rw [he.fderiv,sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm,add_comm]

theorem div_pullFlux (hΦ : ContDiffAt ℝ ∞ Φ y) (hY : ContDiffAt ℝ ∞ Y (Φ y)) :
    divCoord (pullFlux Φ Y) y = (jacRows Φ y).det * divCoord Y (Φ y) := by
  simp only [divCoord,pullFlux_diff hΦ hY]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,
    jacRows_adjugate (hΦ.of_le (by simp)) i,zero_mul,zero_add]
  have he := congrArg (fderiv ℝ (fun w ↦ Y w i) (Φ y)) (adjugate_column Φ y i)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he.trans (by rw [diff_entry (hY.differentiableAt (by simp))])

end RobustWave
