module

public import Solution.EnergySpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Two elementary compactness transfers for a possibly non-separated core. The first only uses distances, the second continuity and dense isometric inclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section
variable {A B E : Type*} [Zero A] [TopologicalSpace A] [PseudoMetricSpace B]
  [MetricSpace E] [CompleteSpace E] {f : A → B} {g : A → E}

theorem compact_of_distance_le (hf : IsCompactOperator f) {C : ℝ} (hc : 0 < C)
    (h : ∀ u v, dist (g u) (g v) ≤ C * dist (f u) (f v)) : IsCompactOperator g := by
  classical
  obtain ⟨K,hK,hN⟩ := hf
  let s := f ⁻¹' K
  refine ⟨closure (g '' s),TotallyBounded.isCompact_of_isClosed
    (TotallyBounded.closure ?_) isClosed_closure,
    mem_of_superset hN (fun u hu ↦ subset_closure (mem_image_of_mem g (show u ∈ s from hu)))⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨T,hT,ht,hU⟩ := Metric.finite_approx_of_totallyBounded
    (hK.totallyBounded.subset (show f '' s ⊆ K from image_preimage_subset _ _))
    (ε / C) (by positivity)
  refine ⟨(g ∘ Function.invFun f) '' T,ht.image _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨y,hy,huy⟩ := mem_iUnion₂.mp (hU (mem_image_of_mem f hu))
  refine mem_iUnion₂.mpr ⟨g (Function.invFun f y),mem_image_of_mem _ hy,
    Metric.mem_ball.mpr ((h u _).trans_lt ?_)⟩
  rw [Function.invFun_eq ((image_subset_range _ _) (hT hy)),mul_comm]
  exact (lt_div_iff₀ hc).mp (Metric.mem_ball.mp huy)

end

section
variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] [T2Space G]

theorem compact_of_comp_dense (e : E →ₗᵢ[ℝ] F) (he : DenseRange e)
    {f : F → G} (hf : Continuous f) (hc : IsCompactOperator (f ∘ e)) :
    IsCompactOperator f := by
  obtain ⟨K,hK,hN⟩ := hc
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨K,hK,Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩⟩
  have hc' : IsClosed {x | x ∈ Metric.ball (0 : F) r → f x ∈ K} := by
    have heq : {x | x ∈ Metric.ball (0 : F) r → f x ∈ K} =
        (Metric.ball 0 r)ᶜ ∪ (f ⁻¹' K) := by ext; simp [imp_iff_not_or]
    rw [heq]
    exact Metric.isOpen_ball.isClosed_compl.union (hK.isClosed.preimage hf)
  intro x
  refine he.induction_on (p := fun y ↦ y ∈ Metric.ball (0 : F) r → f y ∈ K) x hc' ?_
  intro u hu
  exact h (by simpa using hu : u ∈ Metric.ball 0 r)

end

end RobustWave
