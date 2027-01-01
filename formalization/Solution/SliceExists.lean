module

public import Solution.SliceMap

/-! Fubini for the Bochner L² norm, including existence of an L²-valued source and identification of its time slices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {μ : Measure A} {ν : Measure X} {n : ℕ}
    {f : A × X → Vec n} {U : A → Lp (Vec n) 2 ν}

variable [SFinite ν]

omit [SFinite ν] in
theorem section_norm_sq
    (he : ∀ᵐ t ∂μ, (fun x ↦ f (t,x)) =ᵐ[ν] U t) :
    (fun t ↦ ∫ x, ‖f (t,x)‖^2 ∂ν) =ᵐ[μ] fun t ↦ ‖U t‖^2 := by
  filter_upwards [he] with t ht
  have hh := (Lp.memLp _).ae_eq ht.symm
  exact (l2_sq hh).symm.trans (congrArg (· ^ 2) (l2_norm_of_rep ht))

theorem section_norm [SFinite μ] (hf : MemLp f 2 (μ.prod ν))
    (hU : AEStronglyMeasurable U μ)
    (he : ∀ᵐ t ∂μ, (fun x ↦ f (t,x)) =ᵐ[ν] U t) :
    MemLp U 2 μ ∧ l2 μ U = l2 (μ.prod ν) f := by
  have h := section_norm_sq he
  have hU' : MemLp U 2 μ := (memLp_two_iff_integrable_sq_norm hU).mpr
    (hf.norm.integrable_sq.integral_prod_left.congr h)
  refine ⟨hU',(sq_eq_sq₀ (l2_nonneg _ _) (l2_nonneg _ _)).mp ?_⟩
  rw [l2_sq hU',l2_sq hf,integral_prod _ hf.norm.integrable_sq,integral_congr_ae h]

theorem section_exists [SFinite μ] {ι : Type*}
    [TopologicalSpace.SeparableSpace (Lp (Vec n) 2 ν)]
    (b : HilbertBasis ι ℝ (Lp (Vec n) 2 ν)) (hf : MemLp f 2 (μ.prod ν)) :
    ∃ v : A → Lp (Vec n) 2 ν, MemLp v 2 μ ∧
      (∀ᵐ t ∂μ, (fun x ↦ f (t,x)) =ᵐ[ν] v t) ∧ l2 μ v = l2 (μ.prod ν) f := by
  classical
  let F (t : A) (x : X) := f (t,x)
  let v (t : A) := if h : MemLp (F t) 2 ν then h.toLp (F t) else 0
  have he : ∀ᵐ t ∂μ, F t =ᵐ[ν] v t := by
    filter_upwards [section_memLp hf] with t ht
    rw [show v t = ht.toLp _ from dite_eq_left ht]
    exact ht.coeFn_toLp.symm
  have hu := section_norm hf (section_strong b hf.aestronglyMeasurable he) he
  exact ⟨v,hu.1,he,hu.2⟩

end RobustWave
