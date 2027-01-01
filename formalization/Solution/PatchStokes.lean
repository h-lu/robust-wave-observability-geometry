module

public import Solution.PatchExtension

/-! Local divergence theorem in the Riemannian volume and wall measure. Y is a vector density in the chart centered at P.p. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))

namespace Patch
variable (P : Patch B) {y : Vec (m+1)} {w : Vec m}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

variable [T2Space X] [BorelSpace X]
  {Y : Vec (m+1) → Vec (m+1)} {F N : X → ℝ}

theorem integrate_interior (hB : Admissible B) (hF : ContinuousOn F (interior B.D))
    (hf : ∀ x ∉ P.ψ.target, F x = 0) :
    ∫ x, F x ∂B.vol = ∫ y in P.interiorSet, areaFactor B P.ψ y * F (P.ψ y) := by
  refine Eq.trans (setIntegral_eq_integral_of_ae_compl_eq_zero (s := P.ψ '' P.interiorSet) ?_).symm
    (hB.2.2.2.2.2.2.1.param_integral P.volume_param (P.volume_cont hB) F (hF.mono (by rw [P.interior_image]; exact inter_subset_right)))
  · rw [P.interior_image]
    filter_upwards [hB.volumeFacts.supported] with x hx
    exact fun hh ↦ hf x fun he ↦ hh ⟨he,hx⟩

theorem integrate_edge (hB : Admissible B) (hN : ContinuousOn N (frontier B.D))
    (hn : ∀ x ∉ P.ψ.target, N x = 0) :
    ∫ x, N x ∂B.area = ∫ w in P.edgeSet, areaFactor B P.edge w * N (P.edge w) := by
  have hm : Induced B m (frontier B.D) B.area := hB.2.2.2.2.2.2.2
  refine Eq.trans (setIntegral_eq_integral_of_ae_compl_eq_zero (s := P.edge '' P.edgeSet) ?_).symm
    (hm.param_integral (P.edge_param hB) (P.edge_cont hB) N (hN.mono (by rw [P.edge_image hB]; exact inter_subset_right)))
  · rw [P.edge_image hB]
    filter_upwards [show ∀ᵐ x ∂B.area, x ∈ frontier B.D from ae_iff.mpr hm.2.1] with x hx
    exact fun hh ↦ hn x fun he ↦ hh ⟨he,hx⟩

omit [T2Space X] [BorelSpace X] in
theorem interior_flux_integral (hY : P.Supported Y) (hr : ∀ z ∈ P.e.target, ContDiffAt ℝ ∞ Y z)
    (hd : ∀ z ∈ P.e.target, divCoord Y z = density B P.p z * F (P.c.symm z)) :
    ∫ y in P.interiorSet, areaFactor B P.ψ y * F (P.ψ y) =
      ∫ y in half m, divCoord (P.localFlux Y) y := by
  rw [interiorSet,inter_comm,← setIntegral_indicator P.e.open_source.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ P.e.source
  · rw [indicator_of_mem hy,P.volume_factor hy,P.div_inside hr hy,hd _ (P.e.map_source hy),
      mul_assoc]
    rfl
  · rw [indicator_of_notMem hy,P.div_outside hY hy]

omit [T2Space X] [BorelSpace X] in
theorem edge_flux_integral
    (hn : ∀ z ∈ P.e.target, P.ρ z = 0 → fderiv ℝ P.ρ z (Y z) =
      density B P.p z * normalScale B P.p P.ρ z * N (P.c.symm z)) :
    ∫ w in P.edgeSet, areaFactor B P.edge w * N (P.edge w) =
      -(∫ w, P.localFlux Y (wallIn m w) 0) := by
  rw [← integral_indicator P.edgeSet_open.measurableSet,← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ P.edgeSet
  · rw [indicator_of_mem hw,P.edge_factor hw,P.volume_factor hw,localFlux,
      indicator_of_mem (show wallIn m w ∈ P.e.source from hw),P.transport_wall hw,
      hn _ (P.e.map_source hw) (by rw [P.coord _ hw,wallIn_zero,neg_zero])]
    simp only [mul_assoc]
    rfl
  · rw [indicator_of_notMem hw,localFlux,indicator_of_notMem (show wallIn m w ∉ P.e.source from hw)]
    simp

theorem stokes (hB : Admissible B) (hY : P.Supported Y)
    (hr : ∀ z ∈ P.e.target, ContDiffAt ℝ ∞ Y z)
    (hF : ContinuousOn F (interior B.D)) (hf : ∀ x ∉ P.ψ.target, F x = 0)
    (hN : ContinuousOn N (frontier B.D)) (hn : ∀ x ∉ P.ψ.target, N x = 0)
    (hd : ∀ z ∈ P.e.target, divCoord Y z = density B P.p z * F (P.c.symm z))
    (ho : ∀ z ∈ P.e.target, P.ρ z = 0 → fderiv ℝ P.ρ z (Y z) =
      density B P.p z * normalScale B P.p P.ρ z * N (P.c.symm z)) :
    ∫ x, F x ∂B.vol = ∫ x, N x ∂B.area := by
  rw [P.integrate_interior hB hF hf,P.integrate_edge hB hN hn,
      P.interior_flux_integral hY hr hd,P.edge_flux_integral ho]
  exact divergence_half ((P.reg_localFlux hY hr).of_le (by simp)) (P.compact_flux hY)

end Patch

end RobustWave
