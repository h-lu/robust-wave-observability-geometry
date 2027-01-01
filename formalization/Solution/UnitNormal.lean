module

public import Solution.SpatialRegular
public import Solution.Normals

/-! Unit outward vector in a fixed chart and its action on smooth functions. Prove independence of both the defining function and the center. -/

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

variable {ρ σ : Vec d → ℝ}

def normalScale (B : Body d X) (p : X) (ρ : Vec d → ℝ) (y : Vec d) :=
  Real.sqrt (fderiv ℝ ρ y (chartGrad B p ρ y))

def unitOut (B : Body d X) (p : X) (ρ : Vec d → ℝ) (y : Vec d) :=
  (normalScale B p ρ y)⁻¹ • chartGrad B p ρ y

def wallLevel (B : Body d X) (x : X) : Vec d → ℝ := by
  classical
  exact if h : ∃ f, DefinesWall B x f then h.choose else 0

def normalD (B : Body d X) (u : X → E) (x : X) :=
  let c := chartAt (Vec d) x
  fderiv ℝ (u ∘ c.symm) (c x) (unitOut B x (wallLevel B x) (c x))

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.wallLevel_defines (hB : Admissible B) (hx : x ∈ frontier B.D) :
    DefinesWall B x (wallLevel B x) := by
  have he := hB.2.2.2.2.2.1 x hx
  rw [wallLevel,dite_eq_left he]
  exact he.choose_spec

theorem normalScale_pos (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target)
    (hn : fderiv ℝ ρ y ≠ 0) : 0 < normalScale B p ρ y :=
  Real.sqrt_pos.mpr (sharp_pos B hy hn)

theorem Admissible.scale_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hr : ContDiffAt ℝ ∞ ρ y) (hn : fderiv ℝ ρ y ≠ 0) :
    ContDiffAt ℝ ∞ (normalScale B p ρ) y :=
  ((hr.fderiv_right (m := ∞) (by simp)).clm_apply (hB.grad_reg hy hr)).sqrt
    (sharp_pos B hy hn).ne'

theorem Admissible.unit_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hr : ContDiffAt ℝ ∞ ρ y) (hn : fderiv ℝ ρ y ≠ 0) :
    ContDiffAt ℝ ∞ (unitOut B p ρ) y :=
  ((hB.scale_reg hy hr hn).inv (normalScale_pos B hy hn).ne').smul (hB.grad_reg hy hr)

theorem normalScale_form (B : Body d X) (hy : y ∈ (chartAt (Vec d) p).target) (ρ : Vec d → ℝ) :
    normalScale B p ρ y = Real.sqrt (gForm B p y (chartGrad B p ρ y) (chartGrad B p ρ y)) := by
  rw [normalScale,chartGrad,sharp_apply B hy]

theorem unitOut_change (B : Body d X) (h : y ∈ (changeChart x p).source)
    {r : ℝ} (hr : 0 < r)
    (he : fderiv ℝ (changeChart x p) y (chartGrad B x σ y) =
      r • chartGrad B p ρ (changeChart x p y)) :
    fderiv ℝ (changeChart x p) y (unitOut B x σ y) = unitOut B p ρ (changeChart x p y) := by
  have hs : normalScale B x σ y = r * normalScale B p ρ (changeChart x p y) := by
    rw [normalScale_form B (p := x) h.1,normalScale_form B (changeChart_target h),
      form_change B h,he,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  rw [unitOut,hs,map_smul,he,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ hr.ne',unitOut]

theorem Admissible.normalD_chart (hB : Admissible B) (hx : x ∈ frontier B.D)
    (hs : x ∈ (chartAt (Vec d) p).source)
    (hd : DifferentiableAt ℝ ρ (chartAt (Vec d) p x))
    (hn : fderiv ℝ ρ (chartAt (Vec d) p x) ≠ 0)
    (hz : ρ (chartAt (Vec d) p x) = 0)
    (hlev : ∀ᶠ z in 𝓝 (chartAt (Vec d) p x), (chartAt (Vec d) p).symm z ∈ B.D ↔ ρ z ≤ 0)
    (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u x) :
    normalD B u x = fderiv ℝ (u ∘ (chartAt (Vec d) p).symm) (chartAt (Vec d) p x)
      (unitOut B p ρ (chartAt (Vec d) p x)) := by
  obtain ⟨c,hc,he⟩ := normal_transport hs hd hn hz hlev (hB.wallLevel_defines hx)
  have hh := field_reg_at hs hu
  rw [← changeChart_center x p] at he hh ⊢
  simp only [normalD]
  rw [field_deriv_change (changeChart_source hs) (hh.of_le (by simp)),ContinuousLinearMap.comp_apply,
    unitOut_change B (changeChart_source hs) (ρ := ρ) hc he]

theorem Admissible.normalD_continuous (hB : Admissible B)
    (hu : ContMDiff (Iₑ d) 𝓘(ℝ,E) ∞ u) : ContinuousOn (normalD B u) (frontier B.D) := by
  intro p hp
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 p hp
  let c := chartAt (Vec d) p
  have hreg := field_reg_at (p := p) (mem_chart_source (Vec d) p) (hu p)
  have hr : ContinuousAt (fun y ↦ fderiv ℝ (u ∘ c.symm) y (unitOut B p ρ y)) (c p) :=
    (hreg.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
      (hB.unit_reg (mem_chart_target _ _) hρ.1.contDiffAt hρ.2.2.1).continuousAt
  apply (hr.comp (c.continuousAt (mem_chart_source _ _))).continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hρ.near hB),self_mem_nhdsWithin]
      with x hx hx'
    exact hB.normalD_chart hx' hx.1 (hρ.1.differentiable (by simp) _) hx.2.1
      (hx.2.2.2 hx') hx.2.2.1 (hu x)
  · exact hB.normalD_chart hp (mem_chart_source _ _) (hρ.1.differentiable (by simp) _)
      hρ.2.2.1 hρ.2.1 hρ.2.2.2 (hu p)

end RobustWave
