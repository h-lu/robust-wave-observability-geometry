module

public import Solution.RellichBound

/-! Rellich and velocity identities for a single smooth field on an arbitrary admissible body. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem Admissible.green_linear (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    {r q : X → ℝ} (hr : ContMDiff (Iₑ d) Iᵣ ∞ r) (hq : ContMDiff (Iₑ d) Iᵣ ∞ q) :
    (∫ x, (2 * greenTerm B a g x - greenTerm B r q x) ∂B.vol) =
      ∫ x, (2*(a x * normalD B g x) - r x * normalD B q x) ∂B.area := by
  erw [integral_sub ((hB.vol_int (hB.greenTerm_cont ha hg).continuousOn).const_mul 2)
      (hB.vol_int (hB.greenTerm_cont hr hq).continuousOn),
    integral_sub ((hB.area_int (ha.continuous.continuousOn.mul
      (hB.normalD_continuous hg))).const_mul 2)
      (hB.area_int (hr.continuous.continuousOn.mul (hB.normalD_continuous hq))),
    integral_const_mul,integral_const_mul,hB.green ha hg,hB.green hr hq]
  rfl

theorem Admissible.rellich_green (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    (hz : ∀ x ∈ frontier B.D, g x = 0) :
    (∫ x, normalD B a x * normalD B g x^2 ∂B.area) =
      ∫ x, (rellichTerm B a g x + 2 * gradDot B a g x * lap B g x) ∂B.vol := by
  refine Eq.trans ?_ ((hB.green_linear (hB.gradDot_smooth ha hg) hg
    (hB.gradDot_smooth hg hg) ha).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hB.area_ae] with x hx
    rw [gradDot_symm B a g,wall_gradient hB hg hz hx,wall_gradient hB hg hz hx]
    ring
  apply integral_congr_ae
  filter_upwards with x
  unfold rellichTerm greenTerm
  ring

theorem Admissible.velocity_green (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    (hz : ∀ x ∈ frontier B.D, g x = 0) :
    (∫ x, (g x^2 * lap B a x + 2 * gradDot B a g x * g x) ∂B.vol) = 0 := by
  refine Eq.trans ?_ ((hB.green (hg.mul hg) ha).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [greenTerm,Pi.mul_apply,gradDot_mul B hg hg,gradDot_symm B a g]
    ring
  apply integral_eq_zero_of_ae
  filter_upwards [hB.area_ae] with x hx
  simp [hz x hx]

end RobustWave
