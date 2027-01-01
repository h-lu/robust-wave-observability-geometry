module

public import Solution.BasisPower

/-! Integration of a non-negative Parseval expansion with an integrable sum. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

theorem integrate_nonneg_series {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} {g : α → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hp : ∀ i x, 0 ≤ f i x)
    (h : ∀ x, HasSum (fun i ↦ f i x) (g x)) (hg : Integrable g μ) :
    HasSum (fun i ↦ ∫ x, f i x ∂μ) (∫ x, g x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence f hf (fun i ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ (h x).summable) ?_ (.of_forall h)
  · rw [Real.norm_eq_abs,abs_of_nonneg (hp i x)]
  simpa only [fun x ↦ (h x).tsum_eq] using hg

end RobustWave
