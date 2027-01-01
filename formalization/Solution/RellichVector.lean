module

public import Solution.RellichScalar

/-! Summing the multiplier estimate without any dependence on the number of real unknowns. -/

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

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {a g r : X → ℝ} {ρ : Vec d → ℝ}

namespace RellichField
variable (R : RellichField B)
variable {U V Q : X → Vec n}


def slicePair (U V : X → Vec n) (x : X) :=
  ∑ i, 2*(gradDot B R.a (compReal i U) x * compReal i V x)

def sliceRate (U V Q : X → Vec n) (x : X) :=
  ∑ i, R.rate (compReal i U) (compReal i V) (compReal i Q) x

theorem endpoint_sum (hU : ContMDiff (Iₑ d) (Iₑ n) ∞ U) (V : X → Vec n) (hx : x ∈ B.D) :
    |R.slicePair U V x| ≤ R.K * (‖V x‖^2 + gradPair B U U x) := by
  rw [slicePair,EuclideanSpace.real_norm_sq_eq,gradPair_components B (hU x) (hU x),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ R.endpoint hx (compReal i U) (V x i))

theorem control_sum (hU : ContMDiff (Iₑ d) (Iₑ n) ∞ U) (V Q : X → Vec n) (x : X) :
    ∑ i, R.control (compReal i U) (compReal i V) (compReal i Q) x =
      R.sliceRate U V Q x + 2*R.K*(‖V x‖^2 + gradPair B U U x) + ‖Q x - lap B U x‖^2 := by
  simp only [control,sliceRate,EuclideanSpace.real_norm_sq_eq,gradPair_components B (hU x) (hU x),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold compReal
  rw [lap_map B _ (hU x)]
  rfl

theorem wall_sum (hU : ContMDiff (Iₑ d) (Iₑ n) ∞ U) (x : X) :
    R.c * ‖normalD B U x‖^2 = ∑ i, R.c * normalD B (compReal i U) x ^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold compReal
  rw [normalD_map B _ (hU x)]
  rfl


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem vector (hB : Admissible B) (hU : Test B U) (hV : Test B V)
    (hQ : ContMDiff (Iₑ d) (Iₑ n) ∞ Q) :
    (∫ x, R.c * ‖normalD B U x‖^2 ∂B.area) ≤
      ∫ x, R.sliceRate U V Q x + 2*R.K*(‖V x‖^2 + gradPair B U U x) +
        ‖Q x - lap B U x‖^2 ∂B.vol := by
  simp_rw [R.wall_sum hU.1,← R.control_sum hU.1]
  erw [integral_finsetSum _ (fun i _ ↦ hB.area_int (continuousOn_const.mul
      ((hB.normalD_continuous (compReal_smooth i hU.1)).pow 2))),
    integral_finsetSum _ (fun i _ ↦ hB.vol_int
      (R.control_cont hB (compReal_smooth i hU.1) (compReal_smooth i hV.1)
        (compReal_smooth i hQ).continuous).continuousOn)]
  exact Finset.sum_le_sum fun i _ ↦ R.scalar hB (compReal_smooth i hU.1) (compReal_smooth i hV.1)
    (compReal_smooth i hQ).continuous (fun x hx ↦ by simp [hU.2 x hx])
      (fun x hx ↦ by simp [hV.2 x hx])

end RellichField

end RobustWave
