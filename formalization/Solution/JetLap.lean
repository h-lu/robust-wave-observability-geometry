module

public import Solution.JetHess

/-! Contraction of the second derivative bound against the inverse metric on an arbitrary chart. -/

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

local notation "V" => Vec d
variable {a : Vec d → ℝ} {g : Vec d → Vec d}


def lapWeight (B : Body d X) (p : X) (g : V → V) (y : V) :=
  ∑ i, ∑ j, ‖(metric B p y)⁻¹ i j‖ * hessWeight B p g y (axis i) (axis j)

theorem lapWeight_nonneg (B : Body d X) (p : X) (g : V → V) (y : V) :
    0 ≤ lapWeight B p g y := by
  unfold lapWeight hessWeight
  positivity

theorem chartLap_estimate (B : Body d X) (p : X)
    (ha : ContDiffAt ℝ 2 a (g y)) (hg : ContDiffAt ℝ 2 g y) :
    ‖chartLap B p (a ∘ g) y‖ ≤ lapWeight B p g y * twoJetNorm a (g y) := by
  unfold chartLap metricTrace lapWeight
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (spaceHess_estimate B p ha hg _ _) (norm_nonneg _)

theorem chartLap_germ (B : Body d X) (p : X) {r : V → ℝ} (h : a =ᶠ[𝓝 y] r) :
    chartLap B p a y = chartLap B p r y := by
  simp only [chartLap,metricTrace,spaceHess,h.fderiv_eq,h.fderiv.fderiv_eq]

variable [IsManifold (Iₑ d) ∞ X]

theorem lapWeight_cont (hB : Admissible B) (hy : y ∈ (chartAt V p).target)
    (hg : ContDiffAt ℝ ∞ g y) : ContinuousAt (lapWeight B p g) y := by
  unfold lapWeight
  unfold ContinuousAt
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  exact (hB.inverse_smooth hy i j).continuousAt.norm.mul (hessWeight_cont hB hy hg _ _)

end RobustWave
