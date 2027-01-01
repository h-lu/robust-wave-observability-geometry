module

public import Solution.GraphCriterion
public import Solution.MetricBound

/-! Product and localization identities for the scalar intrinsic gradient. The component Cauchy–Schwarz estimate is dimension independent. -/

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

theorem gradDot_mul (B : Body d X) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hg : ContMDiff (Iₑ d) Iᵣ ∞ g) (r : X → ℝ) (x : X) :
    gradDot B (a*g) r x = a x * gradDot B g r x + g x * gradDot B a r x := by
  let c := chartAt (Vec d) x
  have h := mem_chart_source (Vec d) x
  have he : (a*g) ∘ c.symm = (a ∘ c.symm) * (g ∘ c.symm) := rfl
  simp only [gradDot]
  rw [he,fderiv_mul ((field_reg_at h (ha x)).differentiableAt (by simp))
      ((field_reg_at h (hg x)).differentiableAt (by simp)),
    add_apply,smul_apply,smul_apply,Function.comp_apply,Function.comp_apply,c.left_inv h,
    smul_eq_mul,smul_eq_mul]

theorem gradDot_commute (B : Body d X) (ha : ContMDiff (Iₑ d) Iᵣ ∞ a)
    (hg : ContMDiff (Iₑ d) Iᵣ ∞ g) (hr : ContMDiff (Iₑ d) Iᵣ ∞ r) (x : X) :
    gradDot B r (a*g) x =
      gradDot B (a*r) g x + gradDot B (g*r) a x - 2*r x*gradDot B a g x := by
  rw [gradDot_symm B r,gradDot_mul B ha hg,gradDot_mul B ha hr,gradDot_mul B hg hr,
    gradDot_symm B g r,gradDot_symm B a r,gradDot_symm B g a]
  ring

theorem gradDot_cs (B : Body d X) (a g : X → ℝ) (x : X) :
    gradDot B a g x ^ 2 ≤ gradDot B a a x * gradDot B g g x := by
  let c := chartAt (Vec d) x
  let v := chartGrad B x (g ∘ c.symm) (c x)
  have h := mem_chart_target (Vec d) x
  have hh := metric_cs B h (fderiv ℝ (a ∘ c.symm) (c x)) v
  have he : gForm B x (c x) v v = gradDot B g g x :=
    sharp_apply B h (fderiv ℝ (g ∘ c.symm) (c x)) v
  rw [he] at hh
  exact hh

theorem grad_component_sq_le (B : Body d X) (hU : ContMDiff (Iₑ d) (Iₑ n) ∞ U)
    (i : Fin n) (x : X) :
    gradDot B (compReal i U) (compReal i U) x ≤ gradSize B U x ^ 2 := by
  rw [gradSize_sq,gradPair_components B (hU x) (hU x)]
  exact Finset.single_le_sum (f := fun k ↦ gradDot B (compReal k U) (compReal k U) x)
    (fun _ _ ↦ gradDot_self_nonneg B _ _) (Finset.mem_univ i)

theorem grad_component_abs (B : Body d X) (hU : ContMDiff (Iₑ d) (Iₑ n) ∞ U)
    (i : Fin n) (a : X → ℝ) (x : X) :
    |gradDot B a (compReal i U) x| ≤ Real.sqrt (gradDot B a a x) * gradSize B U x := by
  have h := gradDot_self_nonneg B a x
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs,mul_pow,Real.sq_sqrt h]
  exact (gradDot_cs B a _ x).trans (mul_le_mul_of_nonneg_left (grad_component_sq_le B hU i x) h)

end RobustWave
