module

public import Solution.Koszul
public import Solution.PullHess

/-! Coordinate transitions and pullback of the Riemannian form, including all chart overlaps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}

/-- Spatial transition from the chart centered at x to the one centered at p. -/
def changeChart (x p : X) : OpenPartialHomeomorph (Vec d) (Vec d) :=
  (chartAt (Vec d) x).symm.trans (chartAt (Vec d) p)

omit [MeasurableSpace X] in
theorem changeChart_source (h : x ∈ (chartAt (Vec d) p).source) :
    chartAt (Vec d) x x ∈ (changeChart x p).source :=
  ⟨mem_chart_target _ _,by simpa using h⟩

omit [MeasurableSpace X] in
theorem changeChart_center (x p : X) :
    changeChart x p (chartAt (Vec d) x x) = chartAt (Vec d) p x := by
  simp [changeChart]

omit [MeasurableSpace X] in
theorem changeChart_target (h : y ∈ (changeChart x p).source) :
    changeChart x p y ∈ (chartAt (Vec d) p).target :=
  (chartAt (Vec d) p).map_source h.2

omit [MeasurableSpace X] in
theorem changeChart_inv (h : y ∈ (changeChart x p).source) :
    (chartAt (Vec d) x).symm =ᶠ[𝓝 y] (chartAt (Vec d) p).symm ∘ changeChart x p := by
  filter_upwards [(changeChart x p).open_source.mem_nhds h] with z hz
  exact ((chartAt (Vec d) p).left_inv hz.2).symm

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem chart_inv_smooth (hy : y ∈ (chartAt (Vec d) p).target) :
    ContMDiffAt (Iₑ d) (Iₑ d) ∞ (chartAt (Vec d) p).symm y :=
  contMDiffOn_chart_symm.contMDiffAt ((chartAt (Vec d) p).open_target.mem_nhds hy)

omit [MeasurableSpace X] in
theorem chart_smooth (hx : x ∈ (chartAt (Vec d) p).source) :
    ContMDiffAt (Iₑ d) (Iₑ d) ∞ (chartAt (Vec d) p) x :=
  contMDiffOn_chart.contMDiffAt ((chartAt (Vec d) p).open_source.mem_nhds hx)

omit [MeasurableSpace X] in
theorem changeChart_smooth (h : y ∈ (changeChart x p).source) :
    ContDiffAt ℝ ∞ (changeChart x p) y :=
  ((chart_smooth (p := p) h.2).comp y (chart_inv_smooth (p := x) h.1)).contDiffAt

omit [MeasurableSpace X] in
theorem changeChart_bijective (h : y ∈ (changeChart x p).source) :
    Function.Bijective (fderiv ℝ (changeChart x p) y) := by
  have hd : (changeChart x p).MDifferentiable (Iₑ d) (Iₑ d) :=
    (mdifferentiable_chart x).symm.trans (mdifferentiable_chart p)
  have he := hd.mfderiv_bijective h
  rw [mfderiv_eq_fderiv] at he
  exact he

theorem form_change (B : Body d X) (h : y ∈ (changeChart x p).source) (u v : Vec d) :
    let R := fderiv ℝ (changeChart x p) y
    gForm B x y u v = gForm B p (changeChart x p y) (R u) (R v) := by
  have he := changeChart_inv h
  have h1 := (chart_inv_smooth (changeChart_target h)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (Iₑ d) (Iₑ d) (changeChart x p) y :=
    ((changeChart_smooth h).differentiableAt (by simp)).mdifferentiableAt
  have hd := mfderiv_comp y h1 h2
  rw [mfderiv_eq_fderiv] at hd
  simp only [gForm_apply,metric,gram_form]
  rw [he.mfderiv_eq,hd]
  have hh := he.eq_of_nhds
  change (B.g.inner ((chartAt (Vec d) x).symm y)) _ _ = _
  rw [hh]
  rfl

end RobustWave
