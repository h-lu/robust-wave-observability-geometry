module

public import Solution.Observations

/-! Translation of exact weak trajectories to the first part of an observation interval. The potential need only be controlled on the given slab. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {a b t : ℝ}

section Shift
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Time on the longer slab relative to the common left endpoint. -/
def firstTime (a b t : ℝ) := t + (a-b)

def firstPart (a b : ℝ) : ℝ × X ≃ᵐ ℝ × X :=
  (MeasurableEquiv.addRight (a-b)).prodCongr (MeasurableEquiv.refl X)

theorem firstPart_apply (a b : ℝ) (z : ℝ × X) :
    firstPart a b z = (firstTime a b z.1,z.2) := rfl

@[simp] theorem firstTime_left (a b : ℝ) : firstTime a b (-a) = -b := by
  unfold firstTime; ring

theorem firstTime_maps (hab : a ≤ b) : MapsTo (firstTime a b) (J a) (J b) := by
  intro s hs
  change -b ≤ s+(a-b) ∧ s+(a-b) ≤ b
  constructor <;> linarith [hs.1,hs.2]

theorem firstTime_continuous (a b : ℝ) : Continuous (firstTime a b) :=
  continuous_id.add continuous_const

theorem preimage_firstTime (a b t : ℝ) :
    firstTime a b ⁻¹' Icc (-b) (firstTime a b t) = Icc (-a) t := by
  ext s
  simp only [mem_preimage,mem_Icc,firstTime,add_le_add_iff_right]
  exact and_congr_left fun _ ↦ by constructor <;> intro <;> linarith

theorem firstTime_preserves (a b t : ℝ) :
    MeasurePreserving (firstTime a b) (volume.restrict (Icc (-a) t))
      (volume.restrict (Icc (-b) (firstTime a b t))) := by
  have hh : MeasurePreserving (firstTime a b) volume volume :=
    measurePreserving_add_right _ _
  simpa only [preimage_firstTime] using
    hh.restrict_preimage (measurableSet_Icc (a := -b) (b := firstTime a b t))

variable [SFinite μ]

theorem firstPart_preserves (μ : Measure X) [SFinite μ] (a b t : ℝ) (U : Set X) :
    MeasurePreserving (firstPart a b)
      (((volume : Measure ℝ).prod μ).restrict (Icc (-a) t ×ˢ U))
      (((volume : Measure ℝ).prod μ).restrict (Icc (-b) (firstTime a b t) ×ˢ U)) := by
  have hh : MeasurePreserving (firstPart a b)
      ((volume : Measure ℝ).prod μ) ((volume : Measure ℝ).prod μ) :=
    (measurePreserving_add_right _ (a-b)).prod (MeasurePreserving.id μ)
  have he : (firstPart a b) ⁻¹' (Icc (-b) (firstTime a b t) ×ˢ U) =
      Icc (-a) t ×ˢ U := by
    change (firstTime a b ⁻¹' Icc (-b) (firstTime a b t)) ×ˢ U = _
    rw [preimage_firstTime]
  rw [← he]
  exact hh.restrict_preimage_emb (firstPart a b).measurableEmbedding _

theorem firstPart_measure (μ : Measure X) [SFinite μ] (a b : ℝ) :
    MeasurePreserving (firstPart a b) (slab μ a)
      (((volume : Measure ℝ).prod μ).restrict (Icc (-b) (firstTime a b a) ×ˢ univ)) := by
  rw [slab_eq]
  exact firstPart_preserves μ a b a _

theorem firstPart_le (μ : Measure X) [SFinite μ] (hab : a ≤ b) :
    ((volume : Measure ℝ).prod μ).restrict (Icc (-b) (firstTime a b a) ×ˢ univ) ≤ slab μ b := by
  rw [slab_eq]
  apply Measure.restrict_mono _ le_rfl
  exact Set.prod_mono (Icc_subset_Icc le_rfl (by unfold firstTime;linarith)) Subset.rfl

theorem slab_cylinder (μ : Measure X) [SFinite μ] (b : ℝ) (U : Set X) :
    (slab μ b).restrict (J b ×ˢ U) =
      ((volume : Measure ℝ).prod μ).restrict (J b ×ˢ U) := by
  rw [slab_eq,Measure.restrict_restrict_of_subset (Set.prod_mono Subset.rfl (subset_univ U))]

theorem l2_firstPart {F : Type*} [NormedAddCommGroup F] {f : ℝ × X → F}
    (hf : MemLp f 2 (slab μ b)) (hab : a ≤ b) (U : Set X) :
    l2 ((slab μ a).restrict (J a ×ˢ U)) (f ∘ firstPart a b) ≤
      l2 ((slab μ b).restrict (J b ×ˢ U)) f := by
  have he := firstPart_preserves μ a b a U
  have hh := hf.restrict (J b ×ˢ U)
  rw [slab_cylinder] at hh
  rw [slab_cylinder,slab_cylinder,l2,← (firstPart a b).measurableEmbedding.eLpNorm_map_measure,
    J,he.map_eq]
  refine l2_mono ?_ hh
  exact Measure.restrict_mono
    (Set.prod_mono (Icc_subset_Icc le_rfl (by unfold firstTime;linarith)) Subset.rfl) le_rfl

theorem PathL2.firstPart {F : Type*} [NormedAddCommGroup F] {f : ℝ × X → F}
    (hf : PathL2 μ b f) (hab : a ≤ b) : PathL2 μ a (f ∘ firstPart a b) := by
  obtain ⟨U,hU,hf'⟩ := hf.2
  exact ⟨(hf.1.mono_measure (firstPart_le μ hab)).comp_measurePreserving (firstPart_measure μ a b),
    U ∘ firstTime a b,hU.comp (firstTime_continuous a b).continuousOn (firstTime_maps hab),
    fun _ ht ↦ hf' _ (firstTime_maps hab ht)⟩
end Shift

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {M N C : ℝ}
    {V V' : Potential X n} {u p h : ℝ × X → Vec n} {q : ℝ × X → ℝ}
    {v : ℝ → (X → Vec n) → ℝ} {W G : Set (ℝ × X)}

theorem DualPath.firstPart (hv : DualPath B b v) (hab : a ≤ b) :
    DualPath B a (v ∘ firstTime a b) := by
  intro s hs
  have ht := hv _ (firstTime_maps hab hs)
  exact ⟨ht.1,ht.2.comp ((firstTime_continuous a b).continuousWithinAt.tendsto_nhdsWithin
    (firstTime_maps hab))⟩

variable [SFinite B.vol]

theorem InBall.firstPart (hv : InBall B b M V) (hab : a ≤ b) :
    InBall B a M (V ∘ firstPart a b) := by
  have hp := (firstPart_measure B.vol a b).quasiMeasurePreserving
  have hm := firstPart_le B.vol hab
  exact ⟨(hv.1.mono_measure hm).comp_quasiMeasurePreserving hp,
    hp.ae (hv.2.filter_mono (ae_mono hm))⟩

theorem firstPart_impulse (a b t : ℝ) (V : Potential X n) (u : ℝ × X → Vec n)
    (φ : X → Vec n) :
    impulse B a t (V ∘ firstPart a b) (u ∘ firstPart a b) φ =
      impulse B b (firstTime a b t) V u φ :=
  (firstPart_preserves B.vol a b t univ).integral_comp'
    (fun z ↦ ⟪u z,lap B φ z.2⟫ - ⟪V z (u z),φ z.2⟫)

theorem Dynamics.firstPart (hd : Dynamics B b V u v) (hab : a ≤ b) :
    Dynamics B a (V ∘ firstPart a b) (u ∘ firstPart a b) (v ∘ firstTime a b) := by
  intro φ hφ s hs
  have htime : (∫ r in Icc (-a) s, v (firstTime a b r) φ) =
      ∫ r in Icc (-b) (firstTime a b s), v r φ :=
    (firstTime_preserves a b s).integral_comp
      (MeasurableEquiv.addRight (a-b)).measurableEmbedding (fun r ↦ v r φ)
  change pair B u (firstTime a b s) φ = pair B u (firstTime a b (-a)) φ +
      (∫ r in Icc (-a) s, v (firstTime a b r) φ) ∧ v (firstTime a b s) φ =
      v (firstTime a b (-a)) φ + impulse B a s (V ∘ RobustWave.firstPart a b) (u ∘ RobustWave.firstPart a b) φ
  rw [firstTime_left,htime,firstPart_impulse]
  exact hd φ hφ _ (firstTime_maps hab hs)

theorem Weak.firstPart (hw : Weak B b V u v) (hab : a ≤ b) :
    Weak B a (V ∘ firstPart a b) (u ∘ firstPart a b) (v ∘ firstTime a b) :=
  ⟨hw.1.firstPart hab,hw.2.1.firstPart hab,hw.2.2.firstPart hab⟩

theorem xNorm_firstPart (B : Body d X) (a b : ℝ)
    (u : ℝ × X → Vec n) (v : ℝ → (X → Vec n) → ℝ) :
    xNorm B (u ∘ firstPart a b) (v ∘ firstTime a b) (-a) = xNorm B u v (-b) := by
  change xNorm B u v (firstTime a b (-a)) = _
  rw [firstTime_left]

variable {U : Set X}

theorem XEstimate.of_firstPart (hx : XEstimate B a (J a ×ˢ U) (V ∘ firstPart a b) C)
    (hC : 0 ≤ C) (hab : a ≤ b) : XEstimate B b (J b ×ˢ U) V C := by
  intro u v hw
  rw [← xNorm_firstPart B a b]
  exact (hx _ _ (hw.firstPart hab)).trans (mul_le_mul_of_nonneg_left (l2_firstPart hw.1.1 hab U) hC)

theorem OneBall.longer (h : OneBall B a (J a ×ˢ U) n M) (hab : a ≤ b) :
    OneBall B b (J b ×ˢ U) n M := by
  obtain ⟨C,hC,hx⟩ := h
  exact ⟨C,hC,fun V hv ↦ (hx _ (hv.firstPart hab)).of_firstPart hC.le hab⟩

theorem AllBalls.longer (h : AllBalls B a (J a ×ˢ U) n) (hab : a ≤ b) :
    AllBalls B b (J b ×ˢ U) n := fun _ hm ↦ (h _ hm).longer hab

theorem Free.longer (h : Free B a U n) (hab : a ≤ b) : Free B b U n :=
  free_iff_zero_ball.mpr ((free_iff_zero_ball.mp h).longer hab)

end RobustWave
