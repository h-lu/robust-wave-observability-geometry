module

public import Solution.TraceExistence
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Jointly measurable realization of a separable L²-valued measurable map. The realization works for every parameter, including Lebesgue-null times. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {b : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem summable_l2_limit {F : ℕ → Lp E 2 μ} {u : Lp E 2 μ}
    (h : Summable (fun j ↦ dist (F j) u)) :
    ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) atTop (𝓝 (u x)) := by
  have he (j : ℕ) :
      eLpNorm (⇑(F j) - ⇑u) 2 μ = ENNReal.ofReal (dist (F j) u) := by
    rw [Lp.dist_def,ENNReal.ofReal_toReal ((Lp.memLp (F j)).sub (Lp.memLp u)).eLpNorm_ne_top]
  have ht : ∑' j, eLpNorm (⇑(F j) - ⇑u) 2 μ ≠ ⊤ := by
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ dist_nonneg) h]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2) ht]
    with x hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hx.tendsto_atTop_zero

open TopologicalSpace

theorem joint_rep {A : Type*} [MeasurableSpace A] [TopologicalSpace.SeparableSpace (Lp E 2 μ)]
    {U : A → Lp E 2 μ} (h : StronglyMeasurable U) :
    ∃ w : A × X → E, StronglyMeasurable w ∧
      ∀ t, (fun x ↦ w (t,x)) =ᵐ[μ] U t := by
  classical
  let D := denseSeq (Lp E 2 μ)
  let p (j : ℕ) (t : A) (m : ℕ) := dist (U t) (D m) < (1/2:ℝ)^j
  have hp (j : ℕ) (t : A) : ∃ m, p j t m :=
    Metric.denseRange_iff.mp (denseRange_denseSeq _) (U t) _ (by positivity)
  let N (j : ℕ) (t : A) := Nat.find (hp j t)
  have hm (j : ℕ) : Measurable (N j) := by
    apply measurable_find (p := p j) (hp j)
    exact fun k ↦ measurableSet_lt
      (h.dist stronglyMeasurable_const).measurable measurable_const
  let f (j : ℕ) (z : A × X) := D (N j z.1) z.2
  have hf (j : ℕ) : StronglyMeasurable (f j) := by
    have hg : Measurable (fun z : ℕ × X ↦ D z.1 z.2) :=
      measurable_from_prod_countable_right (fun i ↦ (Lp.stronglyMeasurable (D i)).measurable)
    exact (hg.comp (((hm j).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  refine ⟨fun z ↦ limUnder atTop (f · z),StronglyMeasurable.limUnder hf,fun t ↦ ?_⟩
  have ht : Summable (fun j ↦ dist (D (N j t)) (U t)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) ?_
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    intro j
    rw [dist_comm]
    exact le_of_lt (Nat.find_spec (hp j t))
  filter_upwards [summable_l2_limit ht] with x hx
  exact hx.limUnder_eq

variable [InnerProductSpace ℝ E] [IsFiniteMeasure μ]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem slab_l2_of_rep {w : ℝ × X → E} {U : ℝ → Lp E 2 μ}
    (hu : ContinuousOn U (J b)) (hw : AEStronglyMeasurable w (slab μ b))
    (h : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[μ] U t) : MemLp w 2 (slab μ b) := by
  have hm (t : ℝ) (ht : t ∈ J b) : MemLp (fun x ↦ w (t,x)) 2 μ :=
    (Lp.memLp _).ae_eq (h t ht).symm
  refine (memLp_two_iff_integrable_sq_norm hw).mpr ?_
  rw [slab,integrable_prod_iff ((continuous_pow 2).comp_aestronglyMeasurable hw.norm)]
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono (fun t ht ↦ (hm t ht).norm.integrable_sq),
    Integrable.congr (hu.norm.pow 2).integrableOn_Icc ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Pi.pow_apply,norm_pow,norm_norm]
  rw [← l2_sq (hm t ht),l2_norm_of_rep (h t ht)]

theorem continuous_l2_rep [TopologicalSpace.SeparableSpace (Lp E 2 μ)]
    {U : ℝ → Lp E 2 μ} (hb : -b ≤ b) (hu : ContinuousOn U (J b)) :
    ∃ w : ℝ × X → E, PathL2 μ b w ∧ ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[μ] U t := by
  have hc : Continuous (IccExtend hb (fun t ↦ U t)) :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hu)
  obtain ⟨w,hw,he⟩ := joint_rep hc.stronglyMeasurable
  have h (t : ℝ) (ht : t ∈ J b) : (fun x ↦ w (t,x)) =ᵐ[μ] U t := by
    simpa only [IccExtend_of_mem hb _ ht] using he t
  exact ⟨w,⟨slab_l2_of_rep hu hw.aestronglyMeasurable h,U,hu,h⟩,h⟩

end RobustWave
