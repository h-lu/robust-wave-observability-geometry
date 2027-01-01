module

public import Solution.NormIdentities
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-! Spatial L² sections of a jointly measurable representative. Strong measurability follows from its scalar coefficients via the countable orthonormal expansion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {μ : Measure A} {ν : Measure X} {n : ℕ}
    {f : A × X → Vec n} {U : A → Lp (Vec n) 2 ν}

theorem strong_of_basis {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] (b : HilbertBasis ι ℝ E) {F : A → E}
    (h : ∀ i, AEStronglyMeasurable (fun t ↦ ⟪b i,F t⟫) μ) :
    AEStronglyMeasurable F μ := by
  classical
  have : Countable ι := b.orthonormal.countable_of_separableSpace
  let s (T : Finset ι) (t : A) := ∑ i ∈ T, ⟪b i,F t⟫ • b i
  have hs (T : Finset ι) : AEStronglyMeasurable (s T) μ := by
    induction T using Finset.induction_on with
    | empty => simpa only [s,Finset.sum_empty] using
        (aestronglyMeasurable_const (μ := μ) (b := (0:E)))
    | @insert i T hi ih =>
      have h' := ((h i).smul (aestronglyMeasurable_const (b := b i))).add ih
      simpa only [s,Finset.sum_insert hi] using! h'
  apply aestronglyMeasurable_of_tendsto_ae atTop hs
  refine .of_forall fun t ↦ ?_
  have hb := b.hasSum_repr (F t)
  simp only [HilbertBasis.repr_apply_apply] at hb
  exact hb

variable [SFinite ν]

theorem section_strong {ι : Type*} [TopologicalSpace.SeparableSpace (Lp (Vec n) 2 ν)]
    (b : HilbertBasis ι ℝ (Lp (Vec n) 2 ν))
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (he : ∀ᵐ t ∂μ, (fun x ↦ f (t,x)) =ᵐ[ν] U t) : AEStronglyMeasurable U μ := by
  apply strong_of_basis b
  intro i
  have h : AEStronglyMeasurable (fun z : A × X ↦ ⟪b i z.2,f z⟫) (μ.prod ν) :=
    (Lp.aestronglyMeasurable (b i)).comp_snd.inner hf
  refine h.integral_prod_right'.congr ?_
  filter_upwards [he] with t ht
  rw [L2.inner_def]
  exact integral_congr_ae (ht.mono fun x hx ↦ congrArg (⟪b i x,·⟫) hx)

theorem section_memLp [SFinite μ] (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x ↦ f (t,x)) 2 ν := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,hf.norm.integrable_sq.prod_right_ae]
    with t ht ht'
  exact (memLp_two_iff_integrable_sq_norm ht).mpr ht'

end RobustWave
