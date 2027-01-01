module

public import Solution.Gram
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Coordinate quadratic forms, with no flatness assumption on the body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

theorem sum_axis (v : Vec d) : ∑ i, v i • axis i = v := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,axis] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

theorem gram_form {k : ℕ} (B : Body d X) (ψ : Vec k → X) (y u v : Vec k) :
    (∑ i, ∑ j, gram B ψ y i j * u i * v j) =
    let e := (mfderiv (Iₑ k) (Iₑ d) ψ y).comp
      (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
    B.g.inner (ψ y) (e u) (e v) := by
  let L := (mfderiv (Iₑ k) (Iₑ d) ψ y).comp
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
  let g := B.g.inner (ψ y)
  change _ = g (L u) (L v)
  conv_rhs => rw [← sum_axis u,← sum_axis v]
  simp only [map_sum,map_smul,sum_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change g (L (axis i)) (L (axis j)) * u i * v j = _
  ring

theorem gram_pos {k : ℕ} (B : Body d X) {ψ : Vec k → X} {y : Vec k}
    (h : Function.Injective (mfderiv (Iₑ k) (Iₑ d) ψ y)) :
    (gram B ψ y).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact B.g.symm _ _ _
  · intro x hx
    let v : Vec k := WithLp.toLp 2 x
    have hn : v ≠ 0 := by
      intro he
      exact hx (congrArg WithLp.ofLp he)
    have hL := ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective.ne hn)
    rw [map_zero] at hL
    have hh := h.ne hL
    rw [map_zero] at hh
    have hp := B.g.pos (ψ y) _ hh
    have he := gram_form B ψ y v v
    have hq : 0 < (∑ i, ∑ j, gram B ψ y i j * v i * v j) := he.symm ▸ hp
    refine hq.trans_eq ?_
    simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change gram B ψ y i j * x i * x j = _
    ring

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem chart_inv_injective {y : Vec d} (hy : y ∈ (chartAt (Vec d) p).target) :
    Function.Injective (mfderiv (Iₑ d) (Iₑ d) (chartAt (Vec d) p).symm y) :=
  (mdifferentiable_chart (I := Iₑ d) p).symm.mfderiv_injective hy

theorem metric_pos (B : Body d X) {y : Vec d} (hy : y ∈ (chartAt (Vec d) p).target) :
    (metric B p y).PosDef :=
  gram_pos B (chart_inv_injective hy)

end RobustWave
