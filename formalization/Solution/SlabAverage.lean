module

public import Solution.WaveGrowth

/-! Time averages on an arbitrary closed subinterval. The spatial part is the actual full domain with the paper’s prescribed volume. -/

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

variable {b s t : ℝ}

theorem VolumeFacts.local_slab (h : VolumeFacts B) (hs : s ∈ J b) (ht : t ∈ J b) :
    (slab B.vol b).restrict (Icc s t ×ˢ B.D) =
      ((volume : Measure ℝ).restrict (Icc s t)).prod B.vol := by
  have := h.finite
  rw [slab,← Measure.prod_restrict,Measure.restrict_eq_self_of_ae_mem h.ae_mem,
    Measure.restrict_restrict_of_subset (show Icc s t ⊆ J b from Icc_subset_Icc hs.1 ht.2)]

theorem PathL2.local_average {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {w : ℝ × X → G} (hw : PathL2 B.vol b w)
    (h : VolumeFacts B) (hs : s ∈ J b) (ht : t ∈ J b) :
    IntegrableOn (fun r ↦ l2 B.vol (fun x ↦ w (r,x))^2) (Icc s t) ∧
      (∫ r in Icc s t, l2 B.vol (fun x ↦ w (r,x))^2) =
        l2 ((slab B.vol b).restrict (Icc s t ×ˢ B.D)) w ^ 2 := by
  have := h.finite
  have h' := hw.1.mono_measure (Measure.restrict_le_self (s := Icc s t ×ˢ B.D))
  rw [h.local_slab hs ht] at h' ⊢
  have h₂ := h'.norm.integrable_sq
  have he : (fun r ↦ l2 B.vol (fun x ↦ w (r,x))^2) =ᵐ[volume.restrict (Icc s t)]
      fun r ↦ ∫ x, ‖w (r,x)‖^2 ∂B.vol := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact l2_sq (hw.slice (Icc_subset_Icc hs.1 ht.2 hr))
  refine ⟨h₂.integral_prod_left.congr he.symm,?_⟩
  rw [l2_sq h',integral_prod _ h₂]
  exact integral_congr_ae he

theorem energy_average {w p : ℝ × X → Vec n} {q : ℝ × X → ℝ} {A : Potential X n}
    (hw : Energy B b A w p q) (h : VolumeFacts B) (hs : s ∈ J b) (ht : t ∈ J b) :
    let ν := (slab B.vol b).restrict (Icc s t ×ˢ B.D)
    IntegrableOn (fun r ↦ eNorm B w p q r ^ 2) (Icc s t) ∧
      (∫ r in Icc s t, eNorm B w p q r ^ 2) =
        l2 ν w ^ 2 + l2 ν p ^ 2 + l2 ν q ^ 2 := by
  obtain ⟨hu,hu'⟩ := hw.1.1.local_average h hs ht
  obtain ⟨hp,hp'⟩ := hw.2.1.local_average h hs ht
  obtain ⟨hq,hq'⟩ := hw.1.2.1.local_average h hs ht
  have he (r : ℝ) := Real.sq_sqrt (show 0 ≤ l2 B.vol (fun x ↦ w (r,x)) ^ 2 +
      l2 B.vol (fun x ↦ p (r,x)) ^ 2 + l2 B.vol (fun x ↦ q (r,x)) ^ 2 by positivity)
  simp only [eNorm,he]
  refine ⟨Integrable.add (Integrable.add hu hp) hq,?_⟩
  rw [integral_add (Integrable.fun_add hu hp) hq]
  simp only [integral_add hu hp,hu',hp',hq']

end RobustWave
