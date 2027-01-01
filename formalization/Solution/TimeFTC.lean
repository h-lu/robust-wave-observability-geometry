module

public import Solution.ClassicalPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate a scalar identity over space and on the closed prefix of the slab. The only change from closed to half-open intervals is Lebesgue almost everywhere. -/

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

section
variable {b t : ℝ} {μ : Measure X} {A : Set X} {f g : ℝ × X → ℝ}

omit [ChartedSpace (Vec d) X] [TopologicalSpace X] in
theorem prefix_int [SFinite μ] (ht : t ∈ J b) (hf : Integrable f (slab μ b)) :
    Integrable f (((volume : Measure ℝ).restrict (Icc (-b) t)).prod μ) := by
  have hh := hf.mono_measure (prefix_le_slab μ ht)
  rwa [← Measure.restrict_prod_eq_prod_univ] at hh

omit [ChartedSpace (Vec d) X] [TopologicalSpace X] in
theorem prefix_integral [SFinite μ] (ht : t ∈ J b) (hf : Integrable f (slab μ b)) :
    ∫ z in Icc (-b) t ×ˢ univ, f z ∂((volume : Measure ℝ).prod μ) =
      ∫ s in Icc (-b) t, ∫ x, f (s,x) ∂μ := by
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact integral_prod f (prefix_int ht hf)

omit [ChartedSpace (Vec d) X] [TopologicalSpace X] in
theorem integrated_FTC [SFinite μ] (ht : t ∈ J b) (hg : Integrable g (slab μ b))
    (hg' : ∀ᵐ x ∂μ, ContinuousOn (fun s ↦ g (s,x)) (J b))
    (hf : Integrable (fun x ↦ f (t,x)) μ) (hf' : Integrable (fun x ↦ f (-b,x)) μ)
    (hd : ∀ᵐ x ∂μ, ∀ s ∈ J b, HasDerivAt (fun r ↦ f (r,x)) (g (s,x)) s) :
    ∫ x, f (t,x) ∂μ = (∫ x, f (-b,x) ∂μ) + ∫ s in Icc (-b) t, ∫ x, g (s,x) ∂μ := by
  rw [add_comm,← sub_eq_iff_eq_add,← integral_sub hf hf',← integral_prod _ (prefix_int ht hg),
    integral_prod_symm _ (prefix_int ht hg)]
  apply integral_congr_ae
  filter_upwards [hd,hg'] with x hx hx'
  have hs : uIcc (-b) t ⊆ J b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc le_rfl ht.2
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s h ↦ hx s (hs h))
    (hx'.mono hs).intervalIntegrable).symm

end

variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

omit [IsManifold (Iₑ d) ∞ X] in
theorem Admissible.slab_int (hB : Admissible B) {f : ℝ × X → ℝ} (b : ℝ) (hf : Continuous f) :
    Integrable f (slab B.vol b) := by
  have := hB.volumeFacts.finite
  exact slab_integrable hB.2.1 hB.volumeFacts.ae_mem hf.continuousOn

theorem Admissible.pair_increment (hB : Admissible B) (hw : ContMDiff (Iₛ d) (Iₑ n) ∞ w)
    (hφ : Continuous φ) (ht : t ∈ J b) :
    pair B w t φ = pair B w (-b) φ + ∫ s in Icc (-b) t, pair B (dt w) s φ := by
  have := hB.volumeFacts.finite
  have hc := (dt_reg hw).continuous
  apply integrated_FTC (f := fun z ↦ ⟪w z,φ z.2⟫) (g := fun z ↦ ⟪dt w z,φ z.2⟫)
    ht (hB.slab_int b (hc.inner (hφ.comp continuous_snd)))
  · exact .of_forall fun x ↦ ((hc.comp (continuous_id.prodMk (continuous_const (y := x)))).inner
      (𝕜 := ℝ) (continuous_const (y := φ x))).continuousOn
  · exact hB.vol_int (((space_reg hw t).continuous.inner hφ).continuousOn)
  · exact hB.vol_int (((space_reg hw (-b)).continuous.inner hφ).continuousOn)
  · refine .of_forall fun x s _ ↦ ?_
    simpa using (time_hasDeriv hw s x).inner ℝ (hasDerivAt_const s (φ x))

end RobustWave
