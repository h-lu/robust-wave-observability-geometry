module

public import Solution.WallGradient
public import Solution.GradientRules

/-! Derivative of the metric pairing of two gradients. The connection terms cancel, without differentiating the gradient field a second time. -/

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


theorem Admissible.spaceHess_symm (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hf : ContDiffAt ℝ ∞ f y) (v w : Vec d) :
    spaceHess B p y f v w = spaceHess B p y f w v := by
  rw [spaceHess,spaceHess,(hf.isSymmSndFDerivAt (by simp)).eq v w,hB.gamma_symm hy v w]

theorem Admissible.gradDot_diff (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g) (v : Vec d) :
    let c := chartAt (Vec d) p
    fderiv ℝ (gradDot B a g ∘ c.symm) y v =
      spaceHess B p y (a ∘ c.symm) v (chartGrad B p (g ∘ c.symm) y) +
      spaceHess B p y (g ∘ c.symm) v (chartGrad B p (a ∘ c.symm) y) := by
  let c := chartAt (Vec d) p
  have h₁ := field_reg hy (ha _)
  have h₂ := field_reg hy (hg _)
  have he : (gradDot B a g ∘ c.symm) =ᶠ[𝓝 y]
      (fun z ↦ fderiv ℝ (a ∘ c.symm) z (chartGrad B p (g ∘ c.symm) z)) := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    rw [Function.comp_apply,gradDot_chart B (c.map_target hz) (ha _) (hg _),c.right_inv hz]
  have hd := ((h₁.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hh := ((hB.grad_reg hy h₂).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.clm_apply hh).congr_of_eventuallyEq he
  dsimp only
  rw [h.fderiv,hB.grad_hess hy h₂,gForm_symm B p y _ (chartGrad B p (a ∘ c.symm) y),
    spaceHess]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply]
  rw [show gForm B p y (chartGrad B p (a ∘ c.symm) y) _ = _ from sharp_apply B hy _ _,map_add]
  ring

def rellichTerm (B : Body d X) (a g : X → ℝ) (x : X) :=
  2 * gradDot B (gradDot B a g) g x - gradDot B (gradDot B g g) a x -
    gradDot B g g x * lap B a x

theorem Admissible.rellich_chart (hB : Admissible B) (hx : x ∈ (chartAt (Vec d) p).source)
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) (hg : ContMDiff (Iₑ d) Iᵣ ∞ g) :
    let c := chartAt (Vec d) p
    let v := chartGrad B p (g ∘ c.symm) (c x)
    rellichTerm B a g x = 2 * spaceHess B p (c x) (a ∘ c.symm) v v -
      gradDot B g g x * lap B a x := by
  let c := chartAt (Vec d) p
  dsimp only
  have hy := c.map_source hx
  rw [rellichTerm,gradDot_chart B hx (hB.gradDot_smooth ha hg x) (hg x),
    gradDot_chart B hx (hB.gradDot_smooth hg hg x) (ha x),
    hB.gradDot_diff hy ha hg,hB.gradDot_diff hy hg hg,
    hB.spaceHess_symm hy (field_reg_at hx (hg x)) (chartGrad B p (a ∘ c.symm) (c x)) _]
  ring

end RobustWave
