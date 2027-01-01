module

public import Solution.UnitNormal

/-! Scalar gradient pairing, symmetry and locality. Green's integrand with a free smooth multiplier. -/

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
variable {a b g : X → ℝ}

def gradDot (B : Body d X) (a g : X → ℝ) (x : X) :=
  let c := chartAt (Vec d) x
  fderiv ℝ (a ∘ c.symm) (c x) (chartGrad B x (g ∘ c.symm) (c x))

def greenTerm (B : Body d X) (a g : X → ℝ) (x : X) :=
  a x * lap B g x + gradDot B a g x

theorem dual_symm (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (l r : Vec d →L[ℝ] ℝ) : l (sharp B p y r) = r (sharp B p y l) := by
  rw [← sharp_apply B hy l,gForm_symm,sharp_apply B hy]

theorem gradDot_symm (B : Body d X) (a g : X → ℝ) (x : X) :
    gradDot B a g x = gradDot B g a x := dual_symm B (mem_chart_target _ x) _ _

theorem gradDot_self_nonneg (B : Body d X) (a : X → ℝ) (x : X) : 0 ≤ gradDot B a a x := by
  let c := chartAt (Vec d) x
  by_cases hn : fderiv ℝ (a ∘ c.symm) (c x) = 0
  · simp [gradDot,show fderiv ℝ (a ∘ (chartAt (Vec d) x).symm) (chartAt (Vec d) x x) = 0 from hn]
  exact (sharp_pos B (mem_chart_target _ x) hn).le

theorem gradDot_chart (B : Body d X) (h : x ∈ (chartAt (Vec d) p).source)
    (ha : ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ a x) (hg : ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ g x) :
    gradDot B a g x =
      fderiv ℝ (a ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x)
        (chartGrad B p (g ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x)) := by
  have hf := field_reg_at h ha
  have h' := field_reg_at h hg
  rw [← changeChart_center x p] at hf h' ⊢
  have he := changeChart_source h
  simp only [gradDot,chartGrad,field_deriv_change he (hf.of_le (by simp)),
    field_deriv_change he (h'.of_le (by simp)),ContinuousLinearMap.comp_apply,sharp_change B he]

theorem Admissible.gradDot_smooth (hB : Admissible B) (ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a)
    (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g) : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (gradDot B a g) := by
  intro p
  have he := mem_chart_source (Vec d) p
  have hd := (field_reg_at he (ha p)).fderiv_right (m := ∞) (by simp)
  have hr := hd.clm_apply (hB.grad_reg (mem_chart_target _ p) (field_reg_at he (hg p)))
  refine (hr.contMDiffAt.comp p (chart_smooth he)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Vec d) p).open_source.mem_nhds he] with x hx
  exact gradDot_chart B hx (ha x) (hg x)

theorem Admissible.greenTerm_cont (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a) (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g) :
    Continuous (greenTerm B a g) :=
  (ha.continuous.mul (hB.lap_smooth hg).continuous).add (hB.gradDot_smooth ha hg).continuous

omit [IsManifold (Iₑ d) ∞ X] in
theorem gradDot_congr_left (B : Body d X) (h : a =ᶠ[𝓝 x] b) (g : X → ℝ) :
    gradDot B a g x = gradDot B b g x := by
  let c := chartAt (Vec d) x
  have he : a ∘ c.symm =ᶠ[𝓝 (c x)] b ∘ c.symm :=
    h.comp_tendsto (by simpa [c] using
      (c.symm.continuousAt (mem_chart_target _ _)).tendsto)
  simp only [gradDot]
  rw [he.fderiv_eq]

omit [IsManifold (Iₑ d) ∞ X] in
theorem greenTerm_off (B : Body d X) (h : x ∉ tsupport a) (g : X → ℝ) :
    greenTerm B a g x = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  rw [greenTerm,he.eq_of_nhds,gradDot_congr_left B he]
  simp [gradDot,Function.comp_def]

theorem Admissible.greenTerm_chart (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a) (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g) :
    let c := chartAt (Vec d) p
    greenTerm B a g (c.symm y) = a (c.symm y) * chartLap B p (g ∘ c.symm) y +
      fderiv ℝ (a ∘ c.symm) y (chartGrad B p (g ∘ c.symm) y) := by
  let c := chartAt (Vec d) p
  have he := c.map_target hy
  dsimp only
  rw [greenTerm,hB.lap_chart he (hg _),gradDot_chart B he (ha _) (hg _),c.right_inv hy]

end RobustWave
