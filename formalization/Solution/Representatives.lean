module

public import Solution.Dual

/-! Potential representatives on the specified closed slab. No control outside the interval enters these arguments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {b t M N C : ℝ}
    {V V' : Potential X n} {u p h : ℝ × X → Vec n} {q : ℝ × X → ℝ}
    {v : ℝ → (X → Vec n) → ℝ} {W G : Set (ℝ × X)}

theorem InBall.mono (hv : InBall B b M V) (hm : M ≤ N) : InBall B b N V :=
  ⟨hv.1,hv.2.mono fun _ h ↦ h.trans hm⟩

theorem zero_inBall (h : 0 ≤ M) : InBall B b M (0 : Potential X n) :=
  ⟨aestronglyMeasurable_zero,.of_forall fun _ ↦ by simpa using h⟩

theorem inBall_zero_iff : InBall B b 0 V ↔ V =ᵐ[slab B.vol b] 0 := by
  constructor
  · intro hv
    exact hv.2.mono fun _ h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  · intro he
    exact ⟨aestronglyMeasurable_zero.congr he.symm, he.mono fun _ h ↦ by rw [h]; simp⟩

theorem InBall.congr (h : InBall B b M V) (he : V =ᵐ[slab B.vol b] V') :
    InBall B b M V' := by
  refine ⟨h.1.congr he,?_⟩
  filter_upwards [he,h.2] with z hz hz'
  rwa [← hz]

theorem slab_eq {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ] (b : ℝ) :
    slab μ b = ((volume : Measure ℝ).prod μ).restrict (J b ×ˢ univ) :=
  Measure.restrict_prod_eq_prod_univ _

theorem prefix_le_slab {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    (ht : t ∈ J b) :
    ((volume : Measure ℝ).prod μ).restrict (Icc (-b) t ×ˢ univ) ≤ slab μ b := by
  rw [slab_eq]
  exact Measure.restrict_mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl) le_rfl

variable [SFinite B.vol]

theorem impulse_congr (he : V =ᵐ[slab B.vol b] V') (ht : t ∈ J b)
    (u : ℝ × X → Vec n) (φ : X → Vec n) :
    impulse B b t V u φ = impulse B b t V' u φ := by
  apply integral_congr_ae
  filter_upwards [he.filter_mono (ae_mono (prefix_le_slab B.vol ht))] with z hz
  simp only [hz]

theorem Dynamics.congr_potential (h : Dynamics B b V u v) (he : V =ᵐ[slab B.vol b] V') :
    Dynamics B b V' u v := by
  intro φ hφ s hs
  rw [← impulse_congr he hs]
  exact h φ hφ s hs

theorem Weak.congr_potential (h : Weak B b V u v) (he : V =ᵐ[slab B.vol b] V') :
    Weak B b V' u v := ⟨h.1,h.2.1,h.2.2.congr_potential he⟩

theorem Energy.congr_potential (hE : Energy B b V u p q) (he : V =ᵐ[slab B.vol b] V') :
    Energy B b V' u p q := ⟨hE.1,hE.2.1,hE.2.2.congr_potential he⟩

theorem NormalTrace.congr_potential (hh : NormalTrace B b V u p h)
    (he : V =ᵐ[slab B.vol b] V') : NormalTrace B b V' u p h := by
  refine ⟨hh.1,?_⟩
  intro φ hφ s hs
  rw [← impulse_congr he hs]
  exact hh.2 φ hφ s hs

theorem XEstimate.congr_potential (hx : XEstimate B b W V C)
    (he : V =ᵐ[slab B.vol b] V') : XEstimate B b W V' C :=
  fun u v hw ↦ hx u v (hw.congr_potential he.symm)

theorem EEstimate.congr_potential (hx : EEstimate B b W G V C)
    (he : V =ᵐ[slab B.vol b] V') : EEstimate B b W G V' C :=
  fun u p q h hw hh ↦ hx u p q h (hw.congr_potential he.symm) (hh.congr_potential he.symm)

theorem HasTraces.congr_potential (hx : HasTraces B b V) (he : V =ᵐ[slab B.vol b] V') :
    HasTraces B b V' := by
  intro u p q hw
  obtain ⟨h,hh⟩ := hx u p q (hw.congr_potential he.symm)
  exact ⟨h,hh.congr_potential he⟩

theorem free_iff_zero_ball {U : Set X} :
    Free B b U n ↔ OneBall B b (J b ×ˢ U) n 0 := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,fun _ hv ↦ h.congr_potential (inBall_zero_iff.mp hv).symm⟩
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,h 0 (zero_inBall le_rfl)⟩

end RobustWave
