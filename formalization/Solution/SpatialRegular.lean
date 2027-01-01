module

public import Solution.Divergence
public import Solution.Volume

/-! Regularity and integrability for the spatial differential operators on the smooth test core. -/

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

theorem Admissible.gamma_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (v w : Vec d) : ContDiffAt ℝ ∞ (fun z ↦ gamma B p z v w) y := by
  have hd (i j k : Fin d) : ContDiffAt ℝ ∞
      (fun z ↦ fderiv ℝ (fun r ↦ metric B p r j k) z (axis i)) y :=
    ((hB.metric_smooth hy j k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold gamma
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ContDiffAt.sum fun l _ ↦ ?_
  exact (((contDiffAt_const.mul (hB.inverse_smooth hy k l)).mul
    (((hd i j l).add (hd j i l)).sub (hd l i j))).div_const 2).smul contDiffAt_const

theorem Admissible.lap_reg (hB : Admissible B) (hy : y ∈ (chartAt (Vec d) p).target)
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (chartLap B p f) y := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  have h' := h.fderiv_right (m := ∞) (by simp)
  unfold chartLap metricTrace spaceHess
  refine ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ?_
  exact (hB.inverse_smooth hy i j).smul (((h'.clm_apply contDiffAt_const).clm_apply
    contDiffAt_const).sub (h.clm_apply (hB.gamma_reg hy _ _)))

theorem Admissible.lap_smooth (hB : Admissible B) (hu : ContMDiff (Iₑ d) 𝓘(ℝ,E) ∞ u) :
    ContMDiff (Iₑ d) 𝓘(ℝ,E) ∞ (lap B u) := by
  intro a
  let e := chartAt (Vec d) a
  have he := mem_chart_source (Vec d) a
  have hd := hB.lap_reg (mem_chart_target (Vec d) a) (field_reg_at he (hu a))
  refine (hd.contMDiffAt.comp a (chart_smooth he)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds he] with x hx
  exact hB.lap_chart hx (hu x)

variable {U V : X → Vec n}
theorem Admissible.gradPair_smooth (hB : Admissible B) (hu : ContMDiff (Iₑ d) (Iₑ n) ∞ U)
    (hv : ContMDiff (Iₑ d) (Iₑ n) ∞ V) :
    ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (gradPair B U V) := by
  intro a
  let e := chartAt (Vec d) a
  have he := mem_chart_source (Vec d) a
  have hf := (field_reg_at he (hu a)).fderiv_right (m := ∞) (by simp)
  have hg := (field_reg_at he (hv a)).fderiv_right (m := ∞) (by simp)
  have hd : ContDiffAt ℝ ∞ (fun z ↦ gradPairAt B a z (fderiv ℝ (U ∘ e.symm) z)
      (fderiv ℝ (V ∘ e.symm) z)) (e a) := by
    unfold gradPairAt metricTrace
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (hB.inverse_smooth (mem_chart_target _ _) i j).smul
        ((hf.clm_apply contDiffAt_const).inner ℝ (hg.clm_apply contDiffAt_const))
  refine (hd.contMDiffAt.comp a (chart_smooth he)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds he] with x hx
  exact gradPair_chart B hx (hu x) (hv x)

theorem Admissible.gradSize_continuous (hB : Admissible B)
    (hu : ContMDiff (Iₑ d) (Iₑ n) ∞ U) : Continuous (gradSize B U) :=
  (hB.gradPair_smooth hu hu).continuous.sqrt

variable [T2Space X] [OpensMeasurableSpace X]
theorem Test.memLp_lap (hu : Test B U) (hB : Admissible B) : MemLp (lap B U) 2 B.vol :=
  hB.volumeFacts.memLp (hB.lap_smooth hu.1).continuous.continuousOn _
theorem Test.memLp_gradSize (hu : Test B U) (hB : Admissible B) : MemLp (gradSize B U) 2 B.vol :=
  hB.volumeFacts.memLp (hB.gradSize_continuous hu.1).continuousOn _

end RobustWave
