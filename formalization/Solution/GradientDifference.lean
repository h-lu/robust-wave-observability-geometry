module

public import Solution.JointRepresentative
public import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy–Schwarz for the actual metric trace and the reverse triangle inequality for spatial Hilbert–Schmidt lengths. -/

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
variable [IsManifold (Iₑ d) ∞ X]

variable {U V : X → Vec n}

omit [IsManifold (Iₑ d) ∞ X] in
theorem gradSize_nonneg (B : Body d X) (U : X → Vec n) (x : X) : 0 ≤ gradSize B U x :=
  Real.sqrt_nonneg _

omit [IsManifold (Iₑ d) ∞ X] in
theorem gradPairAt_sub (B : Body d X) (p : X) (y : Vec d)
    (L R : Vec d →L[ℝ] Vec n) (a : ℝ) :
    gradPairAt B p y (a • L - R) (a • L - R) =
      gradPairAt B p y L L * (a * a) + (-2 * gradPairAt B p y L R) * a +
        gradPairAt B p y R R := by
  have hs := gradPairAt_symm B p y L R
  have he : -2 * gradPairAt B p y L R =
      -(gradPairAt B p y L R + gradPairAt B p y R L) := by rw [hs]; ring
  rw [he]
  simp only [gradPairAt,metricTrace,sub_apply,smul_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem gradPair_le (B : Body d X) (U V : X → Vec n) (x : X) :
    gradPair B U V x ≤ gradSize B U x * gradSize B V x := by
  let c := chartAt (Vec d) x
  let L := fderiv ℝ (U ∘ c.symm) (c x)
  let R := fderiv ℝ (V ∘ c.symm) (c x)
  have hd : discrim (gradPair B U U x) (-2 * gradPair B U V x) (gradPair B V V x) ≤ 0 := by
    refine discrim_le_zero fun a ↦ ?_
    exact (gradPairAt_nonneg B (mem_chart_target (Vec d) x) (a • L - R)).trans_eq
      (gradPairAt_sub B x (c x) L R a)
  apply le_of_sq_le_sq _ (mul_nonneg (gradSize_nonneg _ _ _) (gradSize_nonneg _ _ _))
  rw [mul_pow,gradSize_sq,gradSize_sq]
  unfold discrim at hd
  nlinarith

theorem gradSize_sub_le (hu : Test B U) (hv : Test B V) (x : X) :
    ‖(gradSize B U - gradSize B V) x‖ ≤ gradSize B (U-V) x := by
  let c := chartAt (Vec d) x
  have hU := (field_reg_at (mem_chart_source (Vec d) x) (hu.1 x)).differentiableAt (by simp)
  have hV := (field_reg_at (mem_chart_source (Vec d) x) (hv.1 x)).differentiableAt (by simp)
  have hd : fderiv ℝ ((U-V) ∘ c.symm) (c x) =
      (1:ℝ) • fderiv ℝ (U ∘ c.symm) (c x) - fderiv ℝ (V ∘ c.symm) (c x) := by
    rw [one_smul]
    exact (hU.hasFDerivAt.sub hV.hasFDerivAt).fderiv
  apply le_of_sq_le_sq _ (gradSize_nonneg _ _ _)
  rw [Real.norm_eq_abs,sq_abs,Pi.sub_apply,sub_sq,gradSize_sq,gradSize_sq,gradSize_sq]
  unfold c at hd
  simp only [gradPair,hd,gradPairAt_sub,mul_one]
  have h := gradPair_le B U V x
  unfold gradPair at h
  nlinarith

end RobustWave
