module

public import Solution.RellichGreen

/-! Dimension-independent bounds for both the Rellich bulk remainder and the endpoint pairings. -/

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

structure RellichField (B : Body d X) where
  a : X → ℝ
  reg : ContMDiff (Iₑ d) Iᵣ ∞ a
  c : ℝ
  K : ℝ
  pos : 0 < c
  one : 1 ≤ K
  wall : ∀ x ∈ frontier B.D, c ≤ normalD B a x
  lap_le : ∀ x ∈ B.D, lap B a x ≤ K
  grad_le : ∀ x ∈ B.D, gradDot B a a x ≤ K
  bulk : ∀ x ∈ B.D, ∀ g, ContMDiff (Iₑ d) Iᵣ ∞ g → |rellichTerm B a g x| ≤ K*gradDot B g g x

theorem Admissible.rellich_field [T2Space X] [SecondCountableTopology X] (hB : Admissible B) :
    Nonempty (RellichField B) := by
  obtain ⟨a,c,ha,hc,hw⟩ := hB.wall_multiplier
  obtain ⟨K,hK,he⟩ := hB.rellich_bound ha
  obtain ⟨L,hL⟩ := hB.2.1.exists_bound_of_continuousOn (hB.lap_smooth ha).continuous.continuousOn
  obtain ⟨G,hG⟩ := hB.2.1.exists_bound_of_continuousOn
    (hB.gradDot_smooth ha ha).continuous.continuousOn
  refine ⟨a,ha,c,max (max 1 K) (max L G),hc,le_max_of_le_left (le_max_left _ _),hw,
    fun x hx ↦ ?_,fun x hx ↦ ?_,fun x hx g hg ↦ (he _ hx g hg).trans ?_⟩
  · exact (le_abs_self _).trans ((hL x hx).trans (le_max_of_le_right (le_max_left _ _)))
  · exact (le_abs_self _).trans ((hG x hx).trans (le_max_of_le_right (le_max_right _ _)))
  exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _))
    (gradDot_self_nonneg B _ _)

namespace RellichField
variable (R : RellichField B)

theorem dot_le (hx : x ∈ B.D) (g : X → ℝ) :
    gradDot B R.a g x^2 ≤ R.K * gradDot B g g x :=
  (gradDot_cs B R.a g x).trans
    (mul_le_mul_of_nonneg_right (R.grad_le _ hx) (gradDot_self_nonneg B _ _))

theorem endpoint (hx : x ∈ B.D) (g : X → ℝ) (p : ℝ) :
    |2*(gradDot B R.a g x * p)| ≤ R.K*(p^2+gradDot B g g x) := by
  have hp := le_mul_of_one_le_left (sq_nonneg p) R.one
  apply abs_le.mpr
  constructor <;> linarith only [hp,R.dot_le hx g,
    sq_nonneg (gradDot B R.a g x + p),sq_nonneg (gradDot B R.a g x - p)]

theorem bulk_upper (hx : x ∈ B.D) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    (r : X → ℝ) (q : ℝ) :
    (rellichTerm B R.a g x + 2*gradDot B R.a g x * lap B g x) +
      (r x^2 * lap B R.a x + 2*gradDot B R.a r x * r x) ≤
      2*(gradDot B R.a r x * r x + gradDot B R.a g x * q) +
        2*R.K * (r x^2 + gradDot B g g x) + (q-lap B g x)^2 := by
  linarith only [R.dot_le hx g,(le_abs_self _).trans (R.bulk _ hx _ hg),
    mul_le_mul_of_nonneg_left (R.lap_le _ hx) (sq_nonneg (r x)),
    mul_nonneg (sq_nonneg (r x)) (zero_le_one.trans R.one),
    sq_nonneg (gradDot B R.a g x + (q-lap B g x))]

end RellichField

end RobustWave
