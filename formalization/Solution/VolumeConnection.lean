module

public import Solution.Density

/-! Metric compatibility, traced Christoffel symbols, and the derivative of the area density in a chart. -/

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

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.dg_eval (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (u v w : Vec d) :
    fderiv ℝ (gForm B p) y u v w = fderiv ℝ (fun z ↦ gForm B p z v w) y u := by
  have h := ((hB.form_smooth hy).differentiableAt (by simp)).hasFDerivAt
  have hh := (h.clm_apply (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
  simp only [ContinuousLinearMap.comp_zero,zero_add] at hh
  exact (DFunLike.congr_fun hh.fderiv u).symm

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.dg_symm (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (u v w : Vec d) :
    fderiv ℝ (gForm B p) y u v w = fderiv ℝ (gForm B p) y u w v := by
  rw [hB.dg_eval hy,hB.dg_eval hy,
    show (fun z ↦ gForm B p z v w) = fun z ↦ gForm B p z w v from
      funext fun z ↦ gForm_symm B p z v w]

theorem Admissible.gamma_symm (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v w : Vec d) : gamma B p y v w = gamma B p y w v := by
  apply gForm_ext B hy
  intro u
  linarith only [hB.koszul hy v w u,hB.koszul hy w v u,hB.dg_symm hy u v w]

theorem Admissible.compatible (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (u v w : Vec d) :
    fderiv ℝ (gForm B p) y u v w =
      gForm B p y (gamma B p y u v) w + gForm B p y (gamma B p y u w) v := by
  linarith only [hB.koszul hy u v w,hB.koszul hy u w v,hB.dg_symm hy u v w]

theorem contract_lower (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (i : Fin d) (v : Vec d) :
    ∑ j, (metric B p y)⁻¹ i j * gForm B p y v (axis j) = v i := by
  have h := sharp_apply B hy (EuclideanSpace.proj i) v
  rw [gForm_symm] at h
  simp [sharp,axis] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _) (metric_inv_symm B _ _ _ _)

theorem Admissible.density_gamma (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v : Vec d) :
    fderiv ℝ (density B p) y v =
      density B p y * ∑ i, gamma B p y (axis i) v i := by
  have hg : ∑ i, ∑ j, (metric B p y)⁻¹ i j * gForm B p y (gamma B p y v (axis i)) (axis j)
      = ∑ i, gamma B p y (axis i) v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [contract_lower B hy,hB.gamma_symm hy]
  have hg' : ∑ i, ∑ j, (metric B p y)⁻¹ i j * gForm B p y (gamma B p y v (axis j)) (axis i)
      = ∑ i, gamma B p y (axis i) v i := by
    rw [← hg,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      congrArg (· * _) (metric_inv_symm B _ _ j i)
  rw [hB.density_deriv hy]
  simp only [hB.form_entry hy,hB.compatible hy,mul_add,Finset.sum_add_distrib]
  rw [hg,hg']
  ring

end RobustWave
