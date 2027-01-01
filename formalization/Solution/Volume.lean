module

public import Solution.Statement

/-! The actual finite Riemannian volume, its support, and basic L² norm identities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Measure
variable {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    {μ ν : Measure A} {u v : A → F}

theorem l2_nonneg (μ : Measure A) (u : A → F) : 0 ≤ l2 μ u := ENNReal.toReal_nonneg

theorem l2_eq_norm (hu : MemLp u 2 μ) : l2 μ u = ‖hu.toLp u‖ := (Lp.norm_toLp _ _).symm

theorem l2_congr (h : u =ᵐ[μ] v) : l2 μ u = l2 μ v :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

theorem l2_eq_zero_iff (hu : MemLp u 2 μ) : l2 μ u = 0 ↔ u =ᵐ[μ] 0 := by
  rw [l2, ENNReal.toReal_eq_zero_iff, or_iff_left hu.eLpNorm_ne_top,
    eLpNorm_eq_zero_iff (by norm_num)]

theorem l2_mono (h : ν ≤ μ) (hu : MemLp u 2 μ) : l2 ν u ≤ l2 μ u :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u h)

theorem l2_restrict_mono {S T : Set A} (hs : S ⊆ T) (hu : MemLp u 2 μ) :
    l2 (μ.restrict S) u ≤ l2 (μ.restrict T) u :=
  l2_mono (Measure.restrict_mono hs le_rfl) (hu.restrict T)

theorem l2_zero_of_eqOn {S : Set A} (hs : MeasurableSet S) (hz : EqOn u 0 S) :
    l2 (μ.restrict S) u = 0 := by
  have h : u =ᵐ[μ.restrict S] 0 := (ae_restrict_mem hs).mono fun _ hx ↦ hz hx
  rw [l2_congr h]
  simp [l2]

theorem l2_triangle (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    l2 μ (u+v) ≤ l2 μ u + l2 μ v := by
  rw [l2_eq_norm (hu.add hv),l2_eq_norm hu,l2_eq_norm hv,MemLp.toLp_add]
  exact norm_add_le _ _

theorem l2_sub_triangle (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    l2 μ (u-v) ≤ l2 μ u + l2 μ v := by
  rw [l2_eq_norm (hu.sub hv),l2_eq_norm hu,l2_eq_norm hv,MemLp.toLp_sub]
  exact norm_sub_le _ _

theorem l2_norm_of_rep {p : Lp F 2 μ} (hu : u =ᵐ[μ] p) : l2 μ u = ‖p‖ := by
  rw [l2_congr hu,Lp.norm_def]; rfl
end Measure

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X}

/-- Common volume consequences of the two different domain hypotheses. -/
structure VolumeFacts (B : Body d X) : Prop where
  compact : IsCompact B.D
  finite : IsFiniteMeasure B.vol
  supported : ∀ᵐ x ∂B.vol, x ∈ interior B.D

theorem Admissible.volumeFacts (h : Admissible B) : VolumeFacts B where
  compact := h.2.1
  finite := h.2.2.2.2.2.2.1.1
  supported := ae_iff.mpr h.2.2.2.2.2.2.1.2.1

theorem SmoothDomain.volumeFacts {Ω : Set (Vec d)} (h : SmoothDomain Ω) :
    VolumeFacts (flat Ω) where
  compact := h.2.2.1.isCompact_closure
  finite := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt h.2.2.1.isCompact_closure.measure_lt_top).ne
  supported := (ae_restrict_mem h.2.1.measurableSet).mono fun _ hx ↦
    interior_maximal subset_closure h.2.1 hx

theorem VolumeFacts.ae_mem (h : VolumeFacts B) : ∀ᵐ x ∂B.vol, x ∈ B.D :=
  h.supported.mono fun _ hx ↦ interior_subset hx

theorem VolumeFacts.memLp [OpensMeasurableSpace X] [T2Space X]
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    (h : VolumeFacts B) {f : X → F} (hf : ContinuousOn f B.D) (p : ℝ≥0∞) :
    MemLp f p B.vol := by
  have := h.finite
  have hm := hf.aestronglyMeasurable (μ := B.vol) h.compact.isClosed.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem h.ae_mem] at hm
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuousOn hf
  exact (memLp_top_of_bound hm C (h.ae_mem.mono hC)).mono_exponent le_top

theorem Test.memLp [OpensMeasurableSpace X] [T2Space X]
    {φ : X → Vec n} (hφ : Test B φ) (h : VolumeFacts B) : MemLp φ 2 B.vol :=
  h.memLp hφ.1.continuous.continuousOn 2

theorem h1_dom_l2 (B : Body d X) (φ : X → Vec n) : l2 B.vol φ ≤ h1 B φ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

end RobustWave
