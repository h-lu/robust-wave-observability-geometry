module

public import Solution.GradientRules

/-! Scalar tests on one component of the vector system, with their exact Riemannian L² norm and the shifted Green pairing. -/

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

variable {a g r : X → ℝ} {U : X → Vec n}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B}
open Core

def onAxis (i : Fin n) (r : X → ℝ) (x : X) := r x • axis i

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace X] [MeasurableSpace X] in
theorem norm_onAxis (i : Fin n) (r : X → ℝ) (x : X) : ‖onAxis i r x‖ = ‖r x‖ := by
  simp [onAxis,norm_smul,axis]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem Test.onAxis (i : Fin n) (hr : ContMDiff (Iₑ d) Iᵣ ∞ r)
    (hz : ∀ x ∈ frontier B.D, r x = 0) : Test B (onAxis i r) :=
  ⟨(ContinuousLinearMap.toSpanSingleton ℝ (axis i)).contMDiff.comp hr,fun x hx ↦ by
    simp [RobustWave.onAxis,hz x hx]⟩

def axisTest (hB : Admissible B) (i : Fin n) (hr : ContMDiff (Iₑ d) Iᵣ ∞ r)
    (hz : ∀ x ∈ frontier B.D, r x = 0) : Core hB n := ofTest hB (Test.onAxis i hr hz)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
@[simp] theorem axisTest_rep (i : Fin n) (hr : ContMDiff (Iₑ d) Iᵣ ∞ r)
    (hz : ∀ x ∈ frontier B.D, r x = 0) :
    (axisTest hB i hr hz).rep = onAxis i r := rfl

omit [IsManifold (Iₑ d) ∞ X] [SecondCountableTopology X] in
theorem axis_norm (i : Fin n) (hr : ContMDiff (Iₑ d) Iᵣ ∞ r)
    (hz : ∀ x ∈ frontier B.D, r x = 0) :
    ‖valL hB n (axisTest hB i hr hz)‖ = l2 B.vol r := by
  rw [valL_norm,axisTest_rep]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (Test.onAxis i hr hz).1.continuous.aestronglyMeasurable hr.continuous.aestronglyMeasurable
    (.of_forall (norm_onAxis _ _)))

theorem Core.shift_ae (u : Core hB n) : shift hB n u =ᵐ[B.vol] (u.rep - lap B u.rep) :=
  (Lp.coeFn_sub (valL hB n u) u.lapL).trans (u.valL_ae.sub u.lapL_ae)

theorem Core.inner_axis (u : Core hB n) (i : Fin n)
    (hr : ContMDiff (Iₑ d) Iᵣ ∞ r) (hz : ∀ x ∈ frontier B.D, r x = 0) :
    ⟪u,axisTest hB i hr hz⟫ =
      ∫ x, r x * (compReal i u.rep x - lap B (compReal i u.rep) x) ∂B.vol := by
  rw [← shift_inner,← shift_symmetric,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [u.shift_ae,(axisTest hB i hr hz).valL_ae] with x hx hx'
  rw [hx,hx',axisTest_rep,onAxis,real_inner_smul_right,axis,EuclideanSpace.inner_single_right]
  have h : lap B (compReal i u.rep) x = lap B u.rep x i :=
    lap_map B (EuclideanSpace.proj i) (u.test.1 _)
  simp [h]

end RobustWave
