module

public import Solution.PatchGreen
public import Solution.Windows
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-! Green's first identity, including its boundary integral, for an arbitrary admissible body. No strict convexity or metric extension across the whole double is needed. -/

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

theorem Admissible.area_ae (hB : Admissible B) : ∀ᵐ x ∂B.area, x ∈ frontier B.D :=
  ae_iff.mpr hB.2.2.2.2.2.2.2.2.1

theorem Admissible.wall_compact [T2Space X] (hB : Admissible B) :
    IsCompact (frontier B.D) := hB.2.1.of_isClosed_subset isClosed_frontier hB.frontier_sub

omit [NormedSpace ℝ E] in
theorem Admissible.area_memLp [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology E]
    (hB : Admissible B) (hu : ContinuousOn u (frontier B.D)) (q : ℝ≥0∞) :
    MemLp u q B.area := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have hm := hu.aestronglyMeasurable (μ := B.area) isClosed_frontier.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hB.area_ae] at hm
  obtain ⟨C,hC⟩ := hB.wall_compact.exists_bound_of_continuousOn hu
  exact (memLp_top_of_bound hm C (hB.area_ae.mono hC)).mono_exponent le_top

omit [NormedSpace ℝ E] in
theorem Admissible.area_int [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology E]
    (hB : Admissible B) (hu : ContinuousOn u (frontier B.D)) : Integrable u B.area :=
  memLp_one_iff_integrable.mp (hB.area_memLp hu 1)

omit [NormedSpace ℝ E] in
theorem Admissible.vol_int [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology E]
    (hB : Admissible B) (hu : ContinuousOn u B.D) : Integrable u B.vol :=
  memLp_one_iff_integrable.mp (hB.volumeFacts.memLp hu 1)

variable [IsManifold (Iₑ d) ∞ X]
variable {a b g : X → ℝ}

variable {ι : Type*} [Fintype ι] {w : ι → X → ℝ}

theorem greenTerm_sum (B : Body d X) (hw : ∀ i, ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (w i))
    (he : ∀ x ∈ B.D, ∑ i, w i x = a x) (g : X → ℝ) (hx : x ∈ interior B.D) :
    greenTerm B a g x = ∑ i, greenTerm B (w i) g x := by
  let c := chartAt (Vec d) x
  have ht : ∀ᶠ y in 𝓝 (c x), c.symm y ∈ interior B.D :=
    c.symm.continuousAt (mem_chart_target _ _) (isOpen_interior.mem_nhds (by simpa [c]))
  have hh : a ∘ c.symm =ᶠ[𝓝 (c x)] fun y ↦ ∑ i, w i (c.symm y) :=
    ht.mono fun _ hy ↦ (he _ (interior_subset hy)).symm
  have hd : fderiv ℝ (a ∘ c.symm) (c x) =
      ∑ i, fderiv ℝ (w i ∘ c.symm) (c x) := by
    rw [hh.fderiv_eq]
    exact fderiv_fun_sum (A := fun i ↦ w i ∘ c.symm) fun i _ ↦
      (field_reg_at (mem_chart_source _ _) (hw i x)).differentiableAt (by simp)
  simp only [greenTerm,gradDot,Finset.sum_add_distrib,← Finset.sum_mul,he _ (interior_subset hx)]
  rw [hd,sum_apply]

variable [T2Space X] [BorelSpace X]

theorem Admissible.green_sum (hB : Admissible B)
    (hw : ∀ i, ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (w i))
    (he : ∀ x ∈ B.D, ∑ i, w i x = a x) (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g)
    (hi : ∀ i, ∫ x, greenTerm B (w i) g x ∂B.vol = ∫ x, w i x * normalD B g x ∂B.area) :
    ∫ x, greenTerm B a g x ∂B.vol = ∫ x, a x * normalD B g x ∂B.area := by
  calc
    _ = ∫ x, ∑ i, greenTerm B (w i) g x ∂B.vol :=
      integral_congr_ae (hB.volumeFacts.supported.mono (fun _ hx ↦ greenTerm_sum B hw he g hx))
    _ = ∑ i, ∫ x, greenTerm B (w i) g x ∂B.vol :=
      integral_finsetSum _ fun i _ ↦ hB.vol_int (hB.greenTerm_cont (hw i) hg).continuousOn
    _ = ∑ i, ∫ x, w i x * normalD B g x ∂B.area := Finset.sum_congr rfl fun i _ ↦ hi i
    _ = ∫ x, ∑ i, w i x * normalD B g x ∂B.area :=
      (integral_finsetSum _ fun i _ ↦ hB.area_int
        ((hw i).continuous.continuousOn.mul (hB.normalD_continuous hg))).symm
    _ = _ := integral_congr_ae (hB.area_ae.mono fun x hx ↦ by
      simp only [← Finset.sum_mul,he x (hB.frontier_sub hx)])

variable [SecondCountableTopology X]
theorem Admissible.green (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a) (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g) :
    ∫ x, greenTerm B a g x ∂B.vol = ∫ x, a x * normalD B g x ∂B.area := by
  cases d with
  | zero => exact (by have := hB.1; omega : False).elim
  | succ m =>
    obtain ⟨T,w,hw,hc,hs,_,he⟩ := hB.patch_partition
    apply hB.green_sum (w := fun i ↦ w i * a) (fun i ↦ (hw i).mul ha) _ hg
    · intro i
      obtain ⟨P,hp⟩ := hs i
      exact P.green_local hB ((hw i).mul ha) hg (hc i).mul_right
        (tsupport_mul_subset_left.trans hp)
    · intro x hx
      simp only [Pi.mul_apply,← Finset.sum_mul,he x hx,one_mul]

theorem Admissible.green_split (hB : Admissible B)
    (ha : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ a) (hg : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ g) :
    (∫ x, a x * lap B g x ∂B.vol) + (∫ x, gradDot B a g x ∂B.vol) =
      ∫ x, a x * normalD B g x ∂B.area := by
  erw [← integral_add (hB.vol_int (ha.continuous.mul (hB.lap_smooth hg).continuous).continuousOn)
    (hB.vol_int (hB.gradDot_smooth ha hg).continuous.continuousOn)]
  exact hB.green ha hg

end RobustWave
