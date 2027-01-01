module

public import Solution.SpatialLap

/-! Contraction of spatial differentials in arbitrary coordinates, with the actual Hilbert–Schmidt norm from the statement. -/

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

variable {U V : X → Vec n}

def gradPairAt (B : Body d X) (p : X) (y : Vec d) (L R : Vec d →L[ℝ] Vec n) :=
  metricTrace B p y (fun v w ↦ ⟪L v,R w⟫)

def gradPair (B : Body d X) (U V : X → Vec n) (x : X) :=
  let c := chartAt (Vec d) x
  gradPairAt B x (c x) (fderiv ℝ (U ∘ c.symm) (c x)) (fderiv ℝ (V ∘ c.symm) (c x))

theorem gradPairAt_components (B : Body d X) (p : X) (y : Vec d) (L R : Vec d →L[ℝ] Vec n) :
    gradPairAt B p y L R =
      ∑ i, ((EuclideanSpace.proj i).comp L) (sharp B p y ((EuclideanSpace.proj i).comp R)) := by
  simp only [gradPairAt,metricTrace,sharp,map_sum,map_smul,smul_eq_mul,PiLp.inner_apply,
    Finset.mul_sum,ContinuousLinearMap.comp_apply]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  simp
  ring

theorem gradPairAt_symm (B : Body d X) (p : X) (y : Vec d) (L R : Vec d →L[ℝ] Vec n) :
    gradPairAt B p y L R = gradPairAt B p y R L := by
  unfold gradPairAt metricTrace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [real_inner_comm,metric_inv_symm]

variable [IsManifold (Iₑ d) ∞ X]

theorem gradPairAt_nonneg (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (L : Vec d →L[ℝ] Vec n) : 0 ≤ gradPairAt B p y L L := by
  rw [gradPairAt_components]
  apply Finset.sum_nonneg
  intro i _
  by_cases hi : ((EuclideanSpace.proj i).comp L) = 0
  · simp only [hi,zero_apply,le_refl]
  · exact (sharp_pos B hy hi).le

theorem gradSize_sq (B : Body d X) (U : X → Vec n) (x : X) :
    gradSize B U x ^ 2 = gradPair B U U x := by
  change Real.sqrt (gradPair B U U x) ^ 2 = _
  exact Real.sq_sqrt (gradPairAt_nonneg B (mem_chart_target _ _) _)

theorem gradPair_chart (B : Body d X) (h : x ∈ (chartAt (Vec d) p).source)
    (hu : ContMDiffAt (Iₑ d) (Iₑ n) ∞ U x) (hv : ContMDiffAt (Iₑ d) (Iₑ n) ∞ V x) :
    gradPair B U V x =
      gradPairAt B p (chartAt (Vec d) p x)
        (fderiv ℝ (U ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x))
        (fderiv ℝ (V ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x)) := by
  have hf := field_reg_at h hu
  have hg := field_reg_at h hv
  rw [← changeChart_center x p] at hf hg ⊢
  let he := changeChart_source h
  unfold gradPair gradPairAt
  dsimp only
  apply trace_change B he
  · intro v w
    rw [field_deriv_change he (hf.of_le (by simp)),field_deriv_change he (hg.of_le (by simp))]
    rfl
  · intro v w
    conv_lhs => rw [← sum_axis v,← sum_axis w]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,smul_eq_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end RobustWave
