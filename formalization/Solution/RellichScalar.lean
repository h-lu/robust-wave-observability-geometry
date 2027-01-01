module

public import Solution.RellichField

/-! Application of the multiplier to the values, first and second time derivatives at one instant. -/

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

variable {q : X → ℝ}

def rate (g r q : X → ℝ) (x : X) := 2*(gradDot B R.a r x * r x + gradDot B R.a g x * q x)

def control (g r q : X → ℝ) (x : X) :=
  R.rate g r q x + 2*R.K * (r x^2 + gradDot B g g x) + (q x-lap B g x)^2

theorem control_cont (hB : Admissible B) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    (hr : ContMDiff (Iₑ d) Iᵣ ∞ r) (hq : Continuous q) : Continuous (R.control g r q) := by
  have ha := R.reg
  exact ((continuous_const.mul ((((hB.gradDot_smooth ha hr).continuous.mul hr.continuous).add
    ((hB.gradDot_smooth ha hg).continuous.mul hq)))).add (continuous_const.mul
      ((hr.continuous.pow 2).add (hB.gradDot_smooth hg hg).continuous))).add
      ((hq.sub (hB.lap_smooth hg).continuous).pow 2)


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem scalar (hB : Admissible B) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g)
    (hr : ContMDiff (Iₑ d) Iᵣ ∞ r) (hq : Continuous q)
    (hz : ∀ x ∈ frontier B.D, g x = 0) (hrz : ∀ x ∈ frontier B.D, r x = 0) :
    (∫ x, R.c * normalD B g x^2 ∂B.area) ≤ ∫ x, R.control g r q x ∂B.vol := by
  have ha := R.reg
  have hgg := hB.gradDot_smooth hg hg
  have hag := hB.gradDot_smooth ha hg
  have har := hB.gradDot_smooth ha hr
  have ht : Continuous (rellichTerm B R.a g) :=
    ((continuous_const.mul (hB.gradDot_smooth hag hg).continuous).sub
      (hB.gradDot_smooth hgg ha).continuous).sub (hgg.continuous.mul (hB.lap_smooth ha).continuous)
  have hu : Continuous (fun x ↦ rellichTerm B R.a g x + 2*gradDot B R.a g x*lap B g x) :=
    ht.add ((continuous_const.mul hag.continuous).mul (hB.lap_smooth hg).continuous)
  have hv : Continuous (fun x ↦ r x^2 * lap B R.a x + 2*gradDot B R.a r x*r x) :=
    ((hr.continuous.pow 2).mul (hB.lap_smooth ha).continuous).add
      ((continuous_const.mul har.continuous).mul hr.continuous)
  have hw := (hB.normalD_continuous hg).pow 2
  calc
    _ ≤ ∫ x, normalD B R.a x * normalD B g x^2 ∂B.area :=
      integral_mono_ae (hB.area_int (continuousOn_const.mul hw))
        (hB.area_int ((hB.normalD_continuous ha).mul hw))
        (hB.area_ae.mono fun x hx ↦ mul_le_mul_of_nonneg_right (R.wall _ hx) (sq_nonneg _))
    _ = (∫ x, rellichTerm B R.a g x + 2*gradDot B R.a g x*lap B g x ∂B.vol) +
        ∫ x, r x^2 * lap B R.a x + 2*gradDot B R.a r x*r x ∂B.vol := by
      rw [hB.rellich_green ha hg hz,hB.velocity_green ha hr hrz,add_zero]
    _ ≤ _ := by
      have h₁ := hB.vol_int hu.continuousOn
      have h₂ := hB.vol_int hv.continuousOn
      rw [← integral_add h₁ h₂]
      exact integral_mono_ae (h₁.fun_add h₂) (hB.vol_int (R.control_cont hB hg hr hq).continuousOn)
        (hB.volumeFacts.ae_mem.mono fun x hx ↦ R.bulk_upper hx hg r (q x))

end RellichField

end RobustWave
