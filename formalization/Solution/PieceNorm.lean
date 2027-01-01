module

public import Solution.Piece

/-! Bound the value and the ordinary differential of each localized component by its intrinsic first jet. Constants vary continuously on the compact chart pieces. -/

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


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

namespace Piece
variable (C : Piece B)


def distFactor (y : V) :=
  Real.sqrt ‖gForm B C.P.p (C.P.e y)‖ * ‖fderiv ℝ C.P.e y‖

set_option synthInstance.maxHeartbeats 120000 in
omit [IsManifold Iₘ ∞ X] in
theorem distFactor_nonneg (y : V) : 0 ≤ C.distFactor y := by
  unfold distFactor
  exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

set_option synthInstance.maxHeartbeats 120000 in
omit [IsManifold Iₘ ∞ X] in
theorem distFactor_cont (hB : Admissible B) (hy : y ∈ C.K) :
    ContinuousAt C.distFactor y := by
  have h := C.loc hy
  have hf : ContinuousAt (fun z ↦ ‖gForm B C.P.p z‖) (C.P.e y) :=
    ContinuousAt.norm (E := V →L[ℝ] V →L[ℝ] ℝ) (hB.form_smooth (C.P.to_chart h)).continuousAt
  exact (hf.comp (C.P.regE y h).continuousAt).sqrt.mul
    ((C.P.regE y h).continuousAt_fderiv (by simp)).norm

theorem gradSize_chart (hu : Test B u) (hy : y ∈ C.P.e.source) :
    gradSize B u (C.P.ψ y) = Real.sqrt (gradPairAt B C.P.p (C.P.e y)
      (fderiv ℝ (u ∘ C.P.c.symm) (C.P.e y))
      (fderiv ℝ (u ∘ C.P.c.symm) (C.P.e y))) := by
  have h := C.P.to_chart hy
  change Real.sqrt (gradPair B u u (C.P.c.symm (C.P.e y))) = _
  rw [gradPair_chart B (C.P.c.map_target h) (hu.1 _) (hu.1 _),C.P.c.right_inv h]

set_option maxHeartbeats 450000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem comp_bound (i : Fin n) (hu : Test B u) (hy : y ∈ C.P.e.source) :
    ‖fderiv ℝ (compReal i u ∘ C.P.ψ) y‖ ≤ C.distFactor y * gradSize B u (C.P.ψ y) := by
  let L := EuclideanSpace.proj i (𝕜 := ℝ)
  have he := (C.P.regE y hy).differentiableAt (by simp)
  have hg := (field_reg (C.P.to_chart hy) (hu.1 _)).differentiableAt (by simp)
  change ‖fderiv ℝ (L ∘ ((u ∘ C.P.c.symm) ∘ C.P.e)) y‖ ≤ _
  rw [fderiv_comp y L.differentiableAt (hg.comp y he),L.fderiv,fderiv_comp y hg he,
    C.gradSize_chart hu hy]
  apply ContinuousLinearMap.opNorm_le_bound
  · exact mul_nonneg (C.distFactor_nonneg y) (Real.sqrt_nonneg _)
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  refine (grad_component_bound B (C.P.to_chart hy)
    (fderiv ℝ (u ∘ C.P.c.symm) (C.P.e y)) i (fderiv ℝ C.P.e y v)).trans ?_
  have h := (fderiv ℝ C.P.e y).le_opNorm v
  exact (mul_le_mul_of_nonneg_left h
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by unfold distFactor; ring)

def weight (y : V) :=
  ‖C.χ (C.P.ψ y)‖ + ‖fderiv ℝ (C.χ ∘ C.P.ψ) y‖ + ‖C.χ (C.P.ψ y)‖ * C.distFactor y

omit [IsManifold Iₘ ∞ X] in
theorem weight_nonneg (y : V) : 0 ≤ C.weight y :=
  add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (C.distFactor_nonneg y))

theorem χ_reg (hy : y ∈ C.P.e.source) :
    ContDiffAt ℝ ∞ (C.χ ∘ C.P.ψ) y :=
  contMDiffAt_iff_contDiffAt.mp ((C.reg _).comp y (C.P.regψ hy))

theorem weight_cont (hB : Admissible B) : ContinuousOn C.weight C.K := by
  intro y hy
  have h := C.χ_reg (C.loc hy)
  exact ((h.continuousAt.norm.add (h.continuousAt_fderiv (by simp)).norm).add
    (h.continuousAt.norm.mul (C.distFactor_cont hB hy))).continuousWithinAt

theorem diff_bound (i : Fin n) (hu : Test B u) (hy : y ∈ C.K) :
    ‖C.localize i u y‖ + ‖fderiv ℝ (C.localize i u) y‖ ≤ C.weight y *
      (‖u (C.P.ψ y)‖ + gradSize B u (C.P.ψ y)) := by
  have ha := (C.χ_reg (C.loc hy)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (compReal i u ∘ C.P.ψ) y :=
    (contMDiffAt_iff_contDiffAt.mp
      ((((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contMDiff.comp hu.1) _).comp y
        (C.P.regψ (C.loc hy)))).differentiableAt (by simp)
  change ‖C.χ (C.P.ψ y) * u (C.P.ψ y) i‖ +
    ‖fderiv ℝ ((C.χ ∘ C.P.ψ) * (compReal i u ∘ C.P.ψ)) y‖ ≤ _
  rw [norm_mul,fderiv_mul ha hb]
  refine (add_le_add (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _))
    (norm_add_le _ _)).trans ?_
  rw [norm_smul,norm_smul]
  have h₁ : ‖(compReal i u ∘ C.P.ψ) y‖ ≤ ‖u (C.P.ψ y)‖ := PiLp.norm_apply_le _ _
  refine (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (C.comp_bound i hu (C.loc hy)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))).trans ?_
  have hg : 0 ≤ gradSize B u (C.P.ψ y) := Real.sqrt_nonneg _
  have hd := C.distFactor_nonneg y
  simp only [Function.comp_apply,weight]
  linarith only [mul_nonneg (norm_nonneg (C.χ (C.P.ψ y))) hg,
    mul_nonneg (norm_nonneg (fderiv ℝ (C.χ ∘ C.P.ψ) y)) hg,
    mul_nonneg (mul_nonneg (norm_nonneg (C.χ (C.P.ψ y))) hd) (norm_nonneg (u (C.P.ψ y)))]

end Piece

end RobustWave
