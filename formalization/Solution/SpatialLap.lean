module

public import Solution.TraceMetric

/-! Local coordinate formula for the frozen Laplace–Beltrami operator on scalar and vector fields. -/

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

def spaceHess (B : Body d X) (p : X) (y : Vec d) (f : Vec d → E) (v w : Vec d) :=
  fderiv ℝ (fderiv ℝ f) y v w - fderiv ℝ f y (gamma B p y v w)

def chartLap (B : Body d X) (p : X) (f : Vec d → E) (y : Vec d) :=
  metricTrace B p y (spaceHess B p y f)

theorem spaceHess_axes (B : Body d X) (p : X) (y : Vec d) (f : Vec d → E) (v w : Vec d) :
    spaceHess B p y f v w = ∑ i, ∑ j, (v i * w j) • spaceHess B p y f (axis i) (axis j) := by
  rw [spaceHess,form_axes,gamma_axes]
  simp only [spaceHess,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]

theorem spaceHess_product (B : Body d X) (p : X) (hf : ContDiffAt ℝ 2 f y) (v w : Vec d) :
    hess B p (f ∘ Prod.snd) (0,y) (0,v) (0,w) = spaceHess B p y f v w := by
  have hg : ContDiffAt ℝ 2 (@Prod.snd ℝ (Vec d)) (0,y) := contDiffAt_snd
  rw [hess,c2_chain hf hg,fderiv_comp _ (hf.differentiableAt (by norm_num)) differentiableAt_snd]
  have he (a : ℝ × Vec d) := (hasFDerivAt_snd (𝕜 := ℝ) (p := a)).fderiv
  simp [spaceHess,c2_second hf,he]

theorem lap_at_center (B : Body d X) (x : X)
    (hu : ContDiffAt ℝ 2 (u ∘ (chartAt (Vec d) x).symm) (chartAt (Vec d) x x)) :
    lap B u x = chartLap B x (u ∘ (chartAt (Vec d) x).symm) (chartAt (Vec d) x x) := by
  unfold lap chartLap metricTrace
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg (_ • ·) (spaceHess_product B x hu (axis i) (axis j))

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem field_reg (hy : y ∈ (chartAt (Vec d) p).target)
    (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u ((chartAt (Vec d) p).symm y)) :
    ContDiffAt ℝ ∞ (u ∘ (chartAt (Vec d) p).symm) y :=
  (hu.comp y (chart_inv_smooth hy)).contDiffAt

omit [MeasurableSpace X] in
theorem field_reg_at (h : x ∈ (chartAt (Vec d) p).source)
    (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u x) :
    ContDiffAt ℝ ∞ (u ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x) :=
  field_reg ((chartAt (Vec d) p).map_source h) (by rwa [(chartAt (Vec d) p).left_inv h])

omit [MeasurableSpace X] in
theorem field_deriv_change (h : y ∈ (changeChart x p).source)
    (hf : ContDiffAt ℝ 2 (u ∘ (chartAt (Vec d) p).symm) (changeChart x p y)) :
    fderiv ℝ (u ∘ (chartAt (Vec d) x).symm) y =
      (fderiv ℝ (u ∘ (chartAt (Vec d) p).symm) (changeChart x p y)).comp
        (fderiv ℝ (changeChart x p) y) := by
  rw [((changeChart_inv h).fun_comp u).fderiv_eq]
  exact fderiv_comp _ (hf.differentiableAt (by norm_num))
    ((changeChart_smooth h).differentiableAt (by simp))

theorem Admissible.spaceHess_change (hB : Admissible B) (h : y ∈ (changeChart x p).source)
    (hf : ContDiffAt ℝ 2 (u ∘ (chartAt (Vec d) p).symm) (changeChart x p y))
    (v w : Vec d) :
    let L := fderiv ℝ (changeChart x p) y
    spaceHess B x y (u ∘ (chartAt (Vec d) x).symm) v w =
      spaceHess B p (changeChart x p y) (u ∘ (chartAt (Vec d) p).symm) (L v) (L w) := by
  let f := u ∘ (chartAt (Vec d) p).symm
  let g := changeChart (d := d) x p
  have hg : ContDiffAt ℝ 2 g y := (changeChart_smooth h).of_le (by simp)
  have he : u ∘ (chartAt (Vec d) x).symm =ᶠ[𝓝 y] f ∘ g := (changeChart_inv h).fun_comp u
  have h₂ : fderiv ℝ (u ∘ (chartAt (Vec d) x).symm) =ᶠ[𝓝 y] fderiv ℝ (f ∘ g) :=
    he.fderiv
  dsimp only
  rw [spaceHess,h₂.fderiv_eq,← c2_second (hf.comp y hg),c2_chain hf hg,
    c2_second hf,c2_second hg,field_deriv_change h hf,ContinuousLinearMap.comp_apply,
    hB.gamma_change h]
  simp only [spaceHess,g,map_add]
  abel

theorem Admissible.lap_chart (hB : Admissible B) (h : x ∈ (chartAt (Vec d) p).source)
    (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u x) :
    lap B u x = chartLap B p (u ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x) := by
  have hf := field_reg_at h hu
  rw [lap_at_center B x ((field_reg_at (mem_chart_source _ x) hu).of_le (by simp)),
    ← changeChart_center x p]
  rw [← changeChart_center x p] at hf
  exact trace_change B (changeChart_source h)
    (hB.spaceHess_change (changeChart_source h) (hf.of_le (by simp))) (spaceHess_axes B _ _ _)

end RobustWave
