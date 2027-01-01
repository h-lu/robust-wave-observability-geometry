module

public import Solution.ComplexWave

/-! Flux identity on a whole Euclidean spatial slice. Only the test field needs spatially compact support. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}

def flux (w : ℝ × Vec d) (v u : ℝ × Vec d → ℂ) := v * D w u - D w v * u

theorem flux_strip (hv : Strip v) (hu : Sm u) (w : ℝ × Vec d) : Strip (flux w v u) :=
  (hv.mul (D_reg hu w)).minus ((hv.der w).mul hu)

theorem flux_der (hv : Sm v) (hu : Sm u) (w z : ℝ × Vec d) :
    D w (flux w v u) z = v z * D w (D w u) z - D w (D w v) z * u z := by
  rw [flux,D_sub (show Sm (v*D w u) from hv.mul (D_reg hu w))
    (show Sm (D w v*u) from (D_reg hv w).mul hu),
    D_mul hv (D_reg hu w),D_mul (D_reg hv w) hu]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
  ring

theorem flux_relation (hv : Sm v) (hu : Sm u) (z : ℝ × Vec d) :
    v z * box u z - box v z * u z =
    (∑ i, D (0,axis i) (flux (0,axis i) v u) z) - D (1,0) (flux (1,0) v u) z := by
  simp only [flux_der hv hu,box,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem Strip.spatial_zero (hv : Strip v) (e : Vec d) (t : ℝ) :
    (∫ x, D (0,e) v (t,x)) = 0 := by
  have he : (fun x ↦ D (0,e) v (t,x)) = fun x ↦ fderiv ℝ (part v t) x e := by
    rw [← part_diffX hv.reg]
    rfl
  have hi : Integrable (fun x ↦ D (0,e) v (t,x)) := ((hv.der (0,e)).slice t).integrable
  rw [he] at hi ⊢
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := e) (f := fun _ ↦ (1:ℂ)) (g := part v t)
    (by simp) (by simpa using hi) (by simpa using (hv.slice t).integrable)
    (fun _ _ ↦ differentiableAt_const _)
    (fun x _ ↦ (hv.slice t).reg.differentiable (by simp) x)
  simpa using h

def source (v u : ℝ × Vec d → ℂ) := v * box u - box v * u

theorem source_pair (hv : Strip v) (hu : Sm u) (t : ℝ) :
    (∫ x, source v u (t,x)) = - ∫ x, D (1,0) (flux (1,0) v u) (t,x) := by
  have hi (w) : Integrable (fun x ↦ D w (flux w v u) (t,x)) :=
    (((flux_strip hv hu w).der w).slice t).integrable
  have hs (i : Fin d) (_ : i ∈ Finset.univ) := hi (0,axis i)
  simp only [source,Pi.sub_apply,Pi.mul_apply,flux_relation hv.reg hu]
  rw [integral_sub (integrable_finsetSum _ hs) (hi _),integral_finsetSum _ hs]
  simp only [Strip.spatial_zero (flux_strip hv hu _),Finset.sum_const_zero,zero_sub]

theorem time_der (hu : Sm u) (x : Vec d) (t : ℝ) :
    HasDerivAt (fun s ↦ u (s,x)) (D (1,0) u (t,x)) t := by
  exact (hu.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem Strip.ftc (hv : Strip v) (ht : t ∈ J b) :
    (∫ s in Icc t b, ∫ x, D (1,0) v (s,x)) =
    (∫ x, v (b,x)) - ∫ x, v (t,x) := by
  have hi : Integrable (D (1,0) v) ((volume.restrict (Icc t b)).prod volume) :=
    ((hv.der _).int b).mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Icc_subset_Icc ht.1 le_rfl) le_rfl) le_rfl)
  rw [← integral_prod _ hi,integral_prod_symm _ hi,← integral_sub
    (show Integrable (fun x ↦ v (b,x)) volume from (hv.slice b).integrable)
    (show Integrable (fun x ↦ v (t,x)) volume from (hv.slice t).integrable)]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ time_der hv.reg x s)
    (((D_reg hv.reg (1,0)).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

theorem source_flux (hv : Strip v) (hu : Sm u) (ht : t ∈ J b) :
    (∫ s in Icc t b, ∫ x, source v u (s,x)) =
      (∫ x, flux (1,0) v u (t,x)) - ∫ x, flux (1,0) v u (b,x) := by
  simp_rw [source_pair hv hu]
  rw [integral_neg,(flux_strip hv hu _).ftc ht,neg_sub]


end Aperture

end RobustWave
