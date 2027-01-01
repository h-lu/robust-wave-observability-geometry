module

public import Solution.SlabSmooth
public import Solution.Representatives

/-! Jointly continuous paths on a compact spatial support give actual continuous L² representatives and finite slab norms. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {X E : Type*} [MeasurableSpace X] [TopologicalSpace X] [NormedAddCommGroup E]
  {b : ℝ} {μ : Measure X} {K : Set X} {u : ℝ × X → E}

omit [TopologicalSpace X] in
theorem slab_finite (μ : Measure X) [IsFiniteMeasure μ] (b : ℝ) :
    IsFiniteMeasure (slab μ b) := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (J b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  unfold slab
  infer_instance

omit [TopologicalSpace X] in
theorem slab_support [SFinite μ] (b : ℝ) (hk : MeasurableSet K) (hs : ∀ᵐ x ∂μ, x ∈ K) :
    ∀ᵐ z ∂slab μ b, z ∈ J b ×ˢ K := by
  have h : slab μ b = ((volume : Measure ℝ).prod μ).restrict (J b ×ˢ K) := by
    rw [slab,← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem hs]
  rw [h]
  exact ae_restrict_mem (measurableSet_Icc.prod hk)

variable [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology E]
    [IsFiniteMeasure μ]

theorem lp_compact_support {f : X → E} (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hf : ContinuousOn f K) (q : ℝ≥0∞) : MemLp f q μ := by
  have hm := hf.aestronglyMeasurable (μ := μ) hK.isClosed.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hm
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound hm C (hs.mono hC)).mono_exponent le_top

variable [SecondCountableTopology X]

theorem slab_memLp (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hu : ContinuousOn u (J b ×ˢ K)) (q : ℝ≥0∞) : MemLp u q (slab μ b) := by
  have := slab_finite μ b
  exact lp_compact_support (isCompact_Icc.prod hK) (slab_support b hK.isClosed.measurableSet hs) hu q

theorem slab_integrable (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hu : ContinuousOn u (J b ×ˢ K)) : Integrable u (slab μ b) :=
  memLp_one_iff_integrable.mp (slab_memLp hK hs hu 1)

omit [T2Space X] [OpensMeasurableSpace X] [SecondCountableTopology X] [SecondCountableTopology E] in
theorem lp_continuous_of_joint (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K) (hu : Continuous u)
    {U : ℝ → Lp E 2 μ} (he : ∀ t, (fun x ↦ u (t,x)) =ᵐ[μ] U t) : Continuous U := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let D := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hD : 0 ≤ D := by unfold D; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : D * δ < ε := by
    have h : (D+1)*δ = ε := mul_div_cancel₀ _ (by linarith : D+1 ≠ 0)
    linarith
  have hnear : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, ‖u (s,x) - u (t,x)‖ < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : ℝ × X ↦ ‖u z - u (t,z.2)‖) :=
      (hu.sub (hu.comp (continuous_const.prodMk continuous_snd))).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [hnear] with s h
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ hsmall
  apply Lp.norm_le_of_ae_bound hδ.le
  filter_upwards [hs,he s,he t,Lp.coeFn_sub (U s) (U t)] with x hx h₁ h₂ h₃
  rw [h₃,Pi.sub_apply,← h₁,← h₂]
  exact (h x hx).le

theorem pathL2_of_joint (hK : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    (hu : Continuous u) (b : ℝ) : PathL2 μ b u := by
  have h (t : ℝ) : MemLp (fun x ↦ u (t,x)) 2 μ :=
    lp_compact_support hK hs (hu.comp (continuous_const.prodMk continuous_id)).continuousOn 2
  let U := fun t ↦ (h t).toLp (fun x ↦ u (t,x))
  have he (t : ℝ) : (fun x ↦ u (t,x)) =ᵐ[μ] U t := (h t).coeFn_toLp.symm
  exact ⟨slab_memLp hK hs hu.continuousOn 2,U,(lp_continuous_of_joint hK hs hu he).continuousOn,
    fun t _ ↦ he t⟩

end RobustWave
