module

public import Solution.FiniteMesh
public import Mathlib.Probability.ProductMeasure

/-! Independent coefficients for a possibly infinite index set. Local bad events on finitely many entries have exactly their Lebesgue volume in the unit cube. Clipping keeps every realization in the cube. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {r s a b M R L : ℝ} {A : Finset E}
open Real
variable {I J : Type*} {D : Set (I → ℝ)}

def cube (I : Type*) := Icc (0 : I → ℝ) 1

theorem in_cube {x : I → ℝ} : x ∈ cube I ↔ ∀ i, x i ∈ Icc (0:ℝ) 1 :=
  ⟨fun h i ↦ ⟨h.1 i,h.2 i⟩,fun h ↦ ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩⟩

def clip (x : I → ℝ) (i : I) := max 0 (min 1 (x i))
theorem clip_cube (x : I → ℝ) : clip x ∈ cube I :=
  in_cube.mpr fun _ ↦ ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem clip_fixed {x : I → ℝ} (hx : x ∈ cube I) : clip x = x := by
  ext i
  rw [clip,min_eq_right ((in_cube.mp hx i).2),max_eq_right ((in_cube.mp hx i).1)]

theorem clip_meas : Measurable (clip (I := I)) :=
  Measurable.of_eval fun i ↦ measurable_const.max (measurable_const.min (measurable_pi_apply i))

theorem clip_restrict (s : Finset I) (x : I → ℝ) :
    s.restrict (clip x) = clip (s.restrict x) := rfl

def unitLaw := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw]

def law (I : Type*) := Measure.infinitePi (fun _ : I ↦ unitLaw)

instance : IsProbabilityMeasure (law I) := by unfold law; infer_instance

def risk (D : Set (I → ℝ)) : ℝ := (law I).real (clip ⁻¹' D)

theorem risk_nonneg (D : Set (I → ℝ)) : 0 ≤ risk D := ENNReal.toReal_nonneg

theorem risk_mono {F : Set (I → ℝ)} (h : D ⊆ F) : risk D ≤ risk F :=
  measureReal_mono (preimage_mono h)

theorem risk_union {F : Set (I → ℝ)} : risk (D ∪ F) ≤ risk D + risk F :=
  by unfold risk; rw [preimage_union]; exact measureReal_union_le _ _

theorem risk_finset (s : Finset J) (D : J → Set (I → ℝ)) :
    risk (⋃ i ∈ s, D i) ≤ ∑ i ∈ s, risk (D i) := by
  simp only [risk,preimage_iUnion]
  exact measureReal_biUnion_finset_le _ _

theorem choose (hD : risk D < 1) : ∃ x ∈ cube I, x ∉ D := by
  by_contra! h
  have he : clip ⁻¹' D = univ := eq_univ_of_forall fun x ↦ h _ (clip_cube x)
  simp [risk,he,measureReal_def] at hD

theorem marginal (s : Finset I) :
    (law I).map s.restrict = (volume : Measure (s → ℝ)).restrict (cube s) := by
  rw [law,Measure.infinitePi_map_restrict]
  unfold unitLaw cube
  rw [← Measure.restrict_pi_pi, pi_univ_Icc]
  rfl

theorem risk_local (s : Finset I) {E : Set (s → ℝ)} (hE : MeasurableSet E) :
    risk (s.restrict ⁻¹' E) = (volume : Measure (s → ℝ)).real (E ∩ cube s) := by
  have hh := clip_meas (I := s) hE
  have he : clip ⁻¹' E ∩ cube s = E ∩ cube s := by
    ext x
    by_cases hx : x ∈ cube s <;> simp [hx,clip_fixed]
  change (law I).real (s.restrict ⁻¹' (clip ⁻¹' E)) = _
  rw [measureReal_def,← Measure.map_apply (show Measurable (s.restrict : (I → ℝ) → s → ℝ) from Measurable.of_eval (fun i ↦ measurable_pi_apply i.val)) hh,marginal,
    Measure.restrict_apply hh,he]
  rfl

theorem real_cube [Fintype I] :
    (volume : Measure (I → ℝ)).real (cube I) = 1 := by
  rw [measureReal_def,cube,Real.volume_Icc_pi_toReal zero_le_one]
  simp

theorem enlarge [Fintype I] (hr : 0 < r) (hs : (Fintype.card I:ℝ)*r ≤ 1) :
    (volume : Measure (I → ℝ)).real (Icc (fun _ ↦ -r) (fun _ ↦ 1+r)) ≤ exp 2 := by
  rw [measureReal_def,Real.volume_Icc_pi_toReal (show (fun _ : I ↦ -r) ≤ (fun _ ↦ 1+r)
    from fun _ ↦ by dsimp; linarith)]
  simp only [Finset.prod_const,Finset.card_univ]
  apply (pow_le_pow_left₀ (by linarith : 0 ≤ 1+r- -r)
    (show 1+r- -r ≤ exp (2*r) by linarith [add_one_le_exp (2*r)]) (Fintype.card I)).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith

end Select

end RobustWave
