module

public import Solution.ContinuousPath

/-! Joint continuity of the gradient norm and the normal derivative of a smooth path. No joint representative is selected by a time-almost-everywhere argument. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

def spatialDiff (p : X) (W : ℝ × X → E) (z : ℝ × Vec d) :=
  fderiv ℝ (fun y ↦ W (z.1,(chartAt (Vec d) p).symm y)) z.2

omit [MeasurableSpace X] in
theorem decoded_smooth (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    {r : ℝ × Vec d} (hr : r.2 ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (W ∘ decode p) r := by
  have hh := (h _).comp r (decode_regular hr)
  simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
    using hh

omit [MeasurableSpace X] in
theorem spatialDiff_eq (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    {r : ℝ × Vec d} (hr : r.2 ∈ (chartAt (Vec d) p).target) :
    spatialDiff p W r = (fderiv ℝ (W ∘ decode p) r).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d)) := by
  have hf := ((decoded_smooth h hr).differentiableAt (by simp)).hasFDerivAt
  have he := hf.comp r.2 (f := fun y : Vec d ↦ (r.1,y)) ((hasFDerivAt_const (𝕜 := ℝ) r.1 r.2).prodMk (hasFDerivAt_id r.2))
  exact he.fderiv

omit [MeasurableSpace X] in
theorem spatialDiff_reg (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    {r : ℝ × Vec d} (hr : r.2 ∈ (chartAt (Vec d) p).target) :
    ContDiffAt ℝ ∞ (spatialDiff p W) r := by
  have hh := (decoded_smooth h hr).fderiv_right (m := ∞) (by simp)
  refine (hh.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℝ (Vec d)))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually
    ((chartAt (Vec d) p).open_target.eventually_mem hr)] with w hw
  exact spatialDiff_eq h hw

omit [MeasurableSpace X] in
theorem spatialDiff_cont (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    ContinuousAt (fun w ↦ spatialDiff p W (coord (d := d) p w)) z :=
  (spatialDiff_reg h (r := coord p z) ((chartAt (Vec d) p).map_source hz)).continuousAt.comp
    (coord_regular hz).continuousAt

def traceD (B : Body d X) (W : ℝ × X → E) (z : ℝ × X) :=
  normalD B (fun x ↦ W (z.1,x)) z.2

theorem Admissible.traceD_continuous (hB : Admissible B) (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W)
    (b : ℝ) : ContinuousOn (traceD B W) (J b ×ˢ frontier B.D) := by
  intro z hz
  obtain ⟨ρ,hρ⟩ := hB.2.2.2.2.2.1 z.2 hz.2
  let c := chartAt (Vec d) z.2
  have he := mem_chart_source (Vec d) z.2
  have hc : ContinuousAt (fun w : ℝ × X ↦ unitOut B z.2 ρ (c w.2)) z :=
    (hB.unit_reg (mem_chart_target _ _) hρ.1.contDiffAt hρ.2.2.1).continuousAt.comp (x := z) (f := fun w : ℝ × X ↦ c w.2)
      ((c.continuousAt he).comp continuousAt_snd)
  apply ((spatialDiff_cont h he).clm_apply hc).continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_snd.eventually (hρ.near hB)),
      self_mem_nhdsWithin] with w hw hw'
    exact hB.normalD_chart hw'.2 hw.1 (hρ.1.differentiable (by simp) _) hw.2.1
      (hw.2.2.2 hw'.2) hw.2.2.1 (space_reg h w.1 _)
  · exact hB.normalD_chart hz.2 he (hρ.1.differentiable (by simp) _)
      hρ.2.2.1 hρ.2.1 hρ.2.2.2 (space_reg h z.1 _)

variable {w : ℝ × X → Vec n}

def gradLength (B : Body d X) (w : ℝ × X → Vec n) (z : ℝ × X) :=
  gradSize B (fun x ↦ w (z.1,x)) z.2

def jointPair (B : Body d X) (w u : ℝ × X → Vec n) (z : ℝ × X) :=
  gradPair B (fun x ↦ w (z.1,x)) (fun x ↦ u (z.1,x)) z.2

theorem Admissible.jointPair_continuous (hB : Admissible B) {u : ℝ × X → Vec n}
    (h : ContMDiff (Iₛ d) (Iₑ n) ∞ w) (hu : ContMDiff (Iₛ d) (Iₑ n) ∞ u) :
    Continuous (jointPair B w u) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let c := chartAt (Vec d) z.2
  have he := mem_chart_source (Vec d) z.2
  let R := fun v : ℝ × X ↦ spatialDiff z.2 w (coord (d := d) z.2 v)
  have hr : ContinuousAt R z := spatialDiff_cont h he
  let Q := fun v : ℝ × X ↦ spatialDiff z.2 u (coord (d := d) z.2 v)
  have hq : ContinuousAt Q z := spatialDiff_cont hu he
  have hd : ContinuousAt (fun v ↦ gradPairAt B z.2 (c v.2) (R v) (Q v)) z := by
    unfold gradPairAt metricTrace
    refine continuousAt_total fun i ↦ continuousAt_total fun j ↦ ?_
    exact ((hB.inverse_smooth (mem_chart_target _ _) i j).continuousAt.comp (x := z) (f := fun w : ℝ × X ↦ c w.2)
      ((c.continuousAt he).comp continuousAt_snd)).smul
      ((hr.clm_apply continuousAt_const).inner (hq.clm_apply continuousAt_const))
  apply hd.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (c.open_source.eventually_mem he)] with v hv
  exact gradPair_chart B hv (space_reg h v.1 _) (space_reg hu v.1 _)

theorem Admissible.gradLength_continuous (hB : Admissible B)
    (h : ContMDiff (Iₛ d) (Iₑ n) ∞ w) : Continuous (gradLength B w) :=
  (hB.jointPair_continuous h h).sqrt

end RobustWave
