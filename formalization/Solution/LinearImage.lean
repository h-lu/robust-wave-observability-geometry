module

public import Solution.Green

/-! Continuous linear images commute with the differential operators. The number of observed components is arbitrary. -/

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

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spaceHess_map (B : Body d X) (p : X) (L : E →L[ℝ] F)
    (hf : ContDiffAt ℝ 2 f y) (v w : Vec d) :
    spaceHess B p y (L ∘ f) v w = L (spaceHess B p y f v w) := by
  have hg := (L.contDiff.comp_contDiffAt _ hf)
  rw [spaceHess,← c2_second hg,c2_chain L.contDiff.contDiffAt hf,
    fderiv_comp y L.differentiableAt (hf.differentiableAt (by norm_num)),spaceHess]
  simp [c2_second hf]

theorem chartLap_map (B : Body d X) (p : X) (L : E →L[ℝ] F)
    (hf : ContDiffAt ℝ 2 f y) :
    chartLap B p (L ∘ f) y = L (chartLap B p f y) := by
  simp only [chartLap,metricTrace,spaceHess_map B p L hf,map_sum,map_smul]

variable [IsManifold (Iₑ d) ∞ X]

theorem lap_map (B : Body d X) (L : E →L[ℝ] F) (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u x) :
    lap B (L ∘ u) x = L (lap B u x) := by
  have h := (field_reg_at (mem_chart_source (Vec d) x) hu).of_le (m := 2) (by simp)
  rw [lap_at_center B x ((L.contDiff.comp_contDiffAt _ h) :
    ContDiffAt ℝ 2 ((L ∘ u) ∘ (chartAt (Vec d) x).symm) _),lap_at_center B x h]
  exact chartLap_map B x L h

theorem normalD_map (B : Body d X) (L : E →L[ℝ] F) (hu : ContMDiffAt (Iₑ d) 𝓘(ℝ,E) ∞ u x) :
    normalD B (L ∘ u) x = L (normalD B u x) := by
  have h := field_reg_at (mem_chart_source (Vec d) x) hu
  simp only [normalD,Function.comp_assoc,fderiv_comp _ L.differentiableAt
    (h.differentiableAt (by simp)),L.fderiv,ContinuousLinearMap.comp_apply]

variable {U V : X → Vec n}
def compReal {A : Type*} (i : Fin n) (u : A → Vec n) := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ) ∘ u
@[simp] theorem compReal_apply {A : Type*} (i : Fin n) (u : A → Vec n) (x : A) :
    compReal i u x = u x i := rfl

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem compReal_smooth (i : Fin n) (hu : ContMDiff (Iₑ d) (Iₑ n) ∞ U) :
    ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (compReal i U) :=
  (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).contDiff.contMDiff.comp hu

theorem gradPair_components (B : Body d X) (hu : ContMDiffAt (Iₑ d) (Iₑ n) ∞ U x)
    (hv : ContMDiffAt (Iₑ d) (Iₑ n) ∞ V x) :
    gradPair B U V x = ∑ i, gradDot B (compReal i U) (compReal i V) x := by
  have h := (field_reg_at (mem_chart_source (Vec d) x) hu).differentiableAt (by simp)
  have h' := (field_reg_at (mem_chart_source (Vec d) x) hv).differentiableAt (by simp)
  simp only [gradPair,gradPairAt_components,gradDot,chartGrad,compReal,Function.comp_assoc,
    fderiv_comp _ (ContinuousLinearMap.differentiableAt _) h,
    fderiv_comp _ (ContinuousLinearMap.differentiableAt _) h',ContinuousLinearMap.fderiv]

theorem greenPair_components (B : Body d X) (hu : ContMDiffAt (Iₑ d) (Iₑ n) ∞ U x)
    (hv : ContMDiffAt (Iₑ d) (Iₑ n) ∞ V x) :
    ⟪U x,lap B V x⟫ + gradPair B U V x =
      ∑ i, greenTerm B (compReal i U) (compReal i V) x := by
  rw [gradPair_components B hu hv]
  simp only [greenTerm,Finset.sum_add_distrib,add_left_inj,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold compReal
  rw [lap_map B _ hv]
  simp [mul_comm]

end RobustWave
