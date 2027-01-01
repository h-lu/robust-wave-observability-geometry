module

public import Solution.LinearImage

/-! The vector Green identities with exactly the spatial operator, trace sign and test core used by Dynamics and NormalTrace. -/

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

variable {U V W : X → Vec n}

theorem normalPair_components (B : Body d X) (U : X → Vec n)
    (hv : ContMDiffAt (Iₑ d) (Iₑ n) ∞ V x) :
    ⟪U x,normalD B V x⟫ = ∑ i, compReal i U x * normalD B (compReal i V) x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold compReal
  rw [normalD_map B _ hv]
  simp [mul_comm]

omit [IsManifold (Iₑ d) ∞ X] in
theorem gradPair_symm (B : Body d X) (U V : X → Vec n) :
    gradPair B U V = gradPair B V U := by
  ext x
  exact gradPairAt_symm B _ _ _ _

variable [T2Space X] [SecondCountableTopology X] [BorelSpace X]

theorem Admissible.green_vector (hB : Admissible B)
    (hu : ContMDiff (Iₑ d) (Iₑ n) ∞ U) (hv : ContMDiff (Iₑ d) (Iₑ n) ∞ V) :
    (∫ x, ⟪U x,lap B V x⟫ ∂B.vol) + (∫ x, gradPair B U V x ∂B.vol) =
      ∫ x, ⟪U x,normalD B V x⟫ ∂B.area := by
  rw [← integral_add (hB.vol_int
      ((hu.continuous.inner (𝕜 := ℝ) (hB.lap_smooth hv).continuous).continuousOn))
    (hB.vol_int (hB.gradPair_smooth hu hv).continuous.continuousOn)]
  calc
    _ = ∫ x, ∑ i, greenTerm B (compReal i U) (compReal i V) x ∂B.vol :=
      integral_congr_ae (.of_forall fun x ↦ greenPair_components B (hu x) (hv x))
    _ = ∑ i, ∫ x, greenTerm B (compReal i U) (compReal i V) x ∂B.vol :=
      integral_finsetSum _ fun i _ ↦ hB.vol_int
        (hB.greenTerm_cont (compReal_smooth i hu) (compReal_smooth i hv)).continuousOn
    _ = ∑ i, ∫ x, compReal i U x * normalD B (compReal i V) x ∂B.area :=
      Finset.sum_congr rfl fun i _ ↦ hB.green (compReal_smooth i hu) (compReal_smooth i hv)
    _ = ∫ x, ∑ i, compReal i U x * normalD B (compReal i V) x ∂B.area :=
      (integral_finsetSum _ fun i _ ↦ hB.area_int
        ((compReal_smooth i hu).continuous.continuousOn.mul
          (hB.normalD_continuous (compReal_smooth i hv)))).symm
    _ = _ := integral_congr_ae (.of_forall fun x ↦ (normalPair_components B U (hv x)).symm)

theorem Test.green (hu : Test B U) (hB : Admissible B)
    (hv : ContMDiff (Iₑ d) (Iₑ n) ∞ V) :
    (∫ x, ⟪U x,lap B V x⟫ ∂B.vol) = -(∫ x, gradPair B U V x ∂B.vol) := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [hB.green_vector hu.1 hv]
  apply integral_eq_zero_of_ae
  filter_upwards [hB.area_ae] with x hx
  simp [hu.2 x hx]

theorem Test.green_normal (hu : Test B U) (hB : Admissible B)
    (hv : ContMDiff (Iₑ d) (Iₑ n) ∞ V) :
    (∫ x, ⟪lap B U x,V x⟫ ∂B.vol) = (∫ x, ⟪U x,lap B V x⟫ ∂B.vol) +
      ∫ x, ⟪normalD B U x,V x⟫ ∂B.area := by
  have h := hB.green_vector hv hu.1
  rw [hu.green hB hv,gradPair_symm B U V]
  simp_rw [real_inner_comm (V _) _]
  linarith

theorem Test.lap_symmetric (hu : Test B U) (hv : Test B V) (hB : Admissible B) :
    (∫ x, ⟪lap B U x,V x⟫ ∂B.vol) = ∫ x, ⟪U x,lap B V x⟫ ∂B.vol := by
  rw [hu.green_normal hB hv.1]
  apply add_eq_left.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [hB.area_ae] with x hx
  simp [hv.2 x hx]

end RobustWave
