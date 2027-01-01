module

public import Solution.JointSpatial

/-! The exact uniform-in-time H¹₀ completion test for a smooth vector path. Smoothness includes both end faces and the wall. -/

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

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

omit [MeasurableSpace X] in
theorem dt_coord (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) (hz : z.2 ∈ (chartAt (Vec d) p).source) :
    dt W z = fderiv ℝ (W ∘ decode p) (coord (d := d) p z) (1,0) := by
  have hd := (decoded_smooth h (r := coord p z)
    ((chartAt (Vec d) p).map_source hz)).differentiableAt (by simp)
  let y := chartAt (Vec d) p z.2
  have he : (fun t ↦ W (t,z.2)) = (W ∘ decode p) ∘ fun t ↦ (t,y) := by
    ext
    simp [decode,y,(chartAt (Vec d) p).left_inv hz]
  rw [dt,he]
  exact (hd.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ y))).deriv

omit [MeasurableSpace X] in
theorem dt_reg (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) :
    ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ (dt W) := by
  intro z
  have he := mem_chart_source (Vec d) z.2
  have hf := decoded_smooth h (r := coord z.2 z) ((chartAt (Vec d) z.2).map_source he)
  let g := fun y ↦ fderiv ℝ (W ∘ decode (d := d) z.2) y (1,0)
  have hg : ContDiffAt ℝ ∞ g (coord z.2 z) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hh : ContMDiffAt (Iₛ d) 𝓘(ℝ,E) ∞ g (coord z.2 z) := by
    simpa +instances only [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,contMDiffAt_iff_contDiffAt]
      using hg
  apply (hh.comp z (coord_regular he)).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually
    ((chartAt (Vec d) z.2).open_source.eventually_mem he)] with r hr
  exact dt_coord h hr

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem time_hasDeriv (h : ContMDiff (Iₛ d) 𝓘(ℝ,E) ∞ W) (t : ℝ) (x : X) :
    HasDerivAt (fun s ↦ W (s,x)) (dt W (t,x)) t :=
  ((time_reg h x).differentiable (by simp) t).hasDerivAt

omit [IsManifold (Iₑ d) ∞ X] in
@[simp] theorem gradSize_zero (B : Body d X) (x : X) : gradSize B (0 : X → Vec n) x = 0 := by
  simp [gradSize,Function.comp_def]

omit [IsManifold (Iₑ d) ∞ X] in
theorem smooth_test_at (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) (ht : t ∈ J b) :
    Test B (fun x ↦ w (t,x)) := ⟨space_reg hw t,hz _ ht⟩

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

omit [IsManifold (Iₑ d) ∞ X] [NormedSpace ℝ E] in
theorem Admissible.cont_path (hB : Admissible B) [SecondCountableTopology E]
    (hw : Continuous W) (b : ℝ) : PathL2 B.vol b W := by
  have := hB.volumeFacts.finite
  exact pathL2_of_joint hB.2.1 hB.volumeFacts.ae_mem hw b

theorem Admissible.classical_H1 (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hz : ∀ t ∈ J b, ∀ x ∈ frontier B.D, w (t,x) = 0) :
    PathH1Zero B b w (gradLength B w) := by
  refine ⟨hB.cont_path hw.continuous b,hB.cont_path (hB.gradLength_continuous hw) b,
    fun _ t x ↦ w (t,x),fun _ ↦ ⟨hw,fun _ ht ↦ smooth_test_at hw hz ht⟩,?_⟩
  intro ε hε
  refine ⟨0,fun _ _ _ _ ↦ ?_⟩
  have h₀ : gradSize B (0 : X → Vec n) = 0 := funext fun _ ↦ gradSize_zero B _
  simp [gradLength,l2,hε,h₀]

theorem Admissible.traceD_memLp (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (b : ℝ) : MemLp (traceD B w) 2 (slab B.area b) := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  exact slab_memLp hB.wall_compact hB.area_ae (hB.traceD_continuous hw b) 2

end RobustWave
