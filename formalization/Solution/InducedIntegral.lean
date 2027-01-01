module

public import Solution.SpatialRegular
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Integration on arbitrary open parametrized pieces of either of the two induced measures. -/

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

variable [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    {k : ℕ} {S : Set X} {μ : Measure X} {ψ : Vec k → X} {U : Set (Vec k)}

structure Param (S : Set X) (ψ : Vec k → X) (U : Set (Vec k)) : Prop where
  op : IsOpen U
  inj : InjOn ψ U
  maps : MapsTo ψ U S
  reg : ContMDiffOn (Iₑ k) (Iₑ d) ∞ ψ U
  immersion : ∀ y ∈ U, Function.Injective (mfderiv (Iₑ k) (Iₑ d) ψ y)

def areaFactor (B : Body d X) (ψ : Vec k → X) (y : Vec k) := Real.sqrt (gram B ψ y).det

omit [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem Param.positive (h : Param (d := d) S ψ U) (B : Body d X) {y} (hy : y ∈ U) :
    0 < areaFactor B ψ y := Real.sqrt_pos.mpr (gram_pos B (h.immersion y hy)).det_pos

omit [T2Space X] [SecondCountableTopology X] in
theorem Param.preimage (h : Param (d := d) S ψ U) {T : Set X} (ht : MeasurableSet T) :
    MeasurableSet (ψ ⁻¹' T ∩ U) := by
  have he := (MeasurableEmbedding.subtype_coe h.op.measurableSet).measurableSet_image'
    (h.reg.continuousOn.domRestrict.measurable ht)
  convert he using 1
  ext x
  simp [and_comm]

omit [SecondCountableTopology X] in
theorem Param.image (h : Param (d := d) S ψ U) : MeasurableSet (ψ '' U) :=
  h.op.measurableSet.image_of_continuousOn_injOn h.reg.continuousOn h.inj

omit [T2Space X] [SecondCountableTopology X] in
theorem Induced.param_measure (hI : Induced B k S μ) (h : Param (d := d) S ψ U) :
    μ.restrict (ψ '' U) = Measure.map ψ
      ((volume.restrict U).withDensity (fun y ↦ ENNReal.ofReal (areaFactor B ψ y))) := by
  ext T ht
  have hp := (h.reg.continuousOn.aemeasurable (μ := volume) h.op.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ fun y ↦ ENNReal.ofReal (areaFactor B ψ y))
  rw [Measure.map_apply_of_aemeasurable hp ht,Measure.restrict_apply ht,
    ← image_preimage_inter,← restrict_withDensity h.op.measurableSet,Measure.restrict_apply'
      h.op.measurableSet,withDensity_apply _ (h.preimage ht)]
  exact hI.2.2 ψ U h.op h.inj h.maps h.reg h.immersion _ inter_subset_right (h.preimage ht)

omit [SecondCountableTopology X] in
theorem Induced.param_integral (hI : Induced B k S μ) (h : Param (d := d) S ψ U)
    (hd : ContinuousOn (areaFactor B ψ) U) (g : X → ℝ)
    (hg : ContinuousOn g (ψ '' U)) :
    ∫ x in ψ '' U, g x ∂μ = ∫ y in U, areaFactor B ψ y * g (ψ y) := by
  have hm := hg.aestronglyMeasurable (μ := μ) h.image
  have hp := (h.reg.continuousOn.aemeasurable (μ := volume) h.op.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ fun y ↦ ENNReal.ofReal (areaFactor B ψ y))
  rw [hI.param_measure h] at hm ⊢
  rw [integral_map hp hm,integral_withDensity_eq_integral_toReal_smul₀
    ((hd.aemeasurable h.op.measurableSet).ennreal_ofReal) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem h.op.measurableSet] with y hy
  rw [ENNReal.toReal_ofReal (h.positive B hy).le,smul_eq_mul]

end RobustWave
