module

public import Solution.Gram
public import Solution.Volume
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-! Restriction of the normalized Hausdorff measure to Euclidean strata, using the injective area formula. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d k : ℕ} {Ω : Set (Vec d)}

theorem flat_induced (Ω S : Set (Vec d)) (k : ℕ) (hs : MeasurableSet S)
    (hf : Measure.euclideanHausdorffMeasure k S ≠ ⊤) :
    Induced (flat Ω) k S ((Measure.euclideanHausdorffMeasure k).restrict S) := by
  refine ⟨isFiniteMeasure_restrict.mpr hf, ae_iff.mp (ae_restrict_mem hs),?_⟩
  intro ψ U ho hi hm hd hinj A hA hmeas
  have hsub : ψ '' A ⊆ S := (hm.mono_left hA).image_subset
  rw [Measure.restrict_apply' hs,inter_eq_self_of_subset_left hsub]
  have hd' := (contMDiffOn_iff_contDiffOn.mp hd).differentiableOn (by simp)
  have he := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hmeas
    (fun y hy ↦ (hd' y (hA hy)).differentiableAt (ho.mem_nhds (hA hy)))
    (fun y hy ↦ flat_immersion (hinj y (hA hy))) (hi.mono hA)
  rw [finrank_euclideanSpace_fin] at he
  simp_rw [flat_gram_density]
  exact he.symm

theorem flat_volume_induced (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    Induced (flat Ω) d Ω (flat Ω).vol := by
  have hf : Measure.euclideanHausdorffMeasure d Ω ≠ ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact ((measure_mono subset_closure).trans_lt hb.isCompact_closure.measure_lt_top).ne
  have h := flat_induced Ω Ω d ho.measurableSet hf
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h
  exact h

theorem flat_area_eq (Ω : Set (Vec d)) :
    (flat Ω).area = (Measure.euclideanHausdorffMeasure (d-1)).restrict (frontier Ω) := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure,Measure.restrict_smul]
  rfl

theorem flat_area_induced (hf : Measure.euclideanHausdorffMeasure (d-1) (frontier Ω) ≠ ⊤) :
    Induced (flat Ω) (d-1) (frontier Ω) (flat Ω).area := by
  rw [flat_area_eq]
  exact flat_induced _ _ _ isClosed_frontier.measurableSet hf

end RobustWave
