module

public import Solution.ProfileIndex

/-! Bounds for all fixed derivatives under affine maps with polynomially bounded coefficients. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {P : Track d (Vec d) W}
  {K N : ι → ℝ} {p c : ι → Flat d} {v : ι → Vec d}
  {F G : ι → Flat d → ℂ}

open Aperture StarFront

theorem poly_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E → ℂ}
    {x w : ι → E} (hs : ∀ᶠ i in R.l, Sm (f i))
    (hf : ∀ n : ℕ, Poly R (fun i ↦ ‖iteratedFDeriv ℝ n (f i) (x i)‖))
    (hw : Poly R (fun i ↦ ‖w i‖)) (n : ℕ) :
    Poly R (fun i ↦ ‖iteratedFDeriv ℝ n (D (w i) (f i)) (x i)‖) := by
  apply (hw.mul (hf (n+1))).mono
  filter_upwards [hs] with i hi
  rw [abs_of_nonneg (norm_nonneg _),Pi.mul_apply]
  apply le_trans _ (le_abs_self _)
  rw [← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const
    ((hi.fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)

theorem poly_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Track d (Vec d) W) {f : ι → E → ℂ} {φ : ι → Flat d → E}
    {A : ι → Flat d →L[ℝ] E}
    (hs : ∀ᶠ i in R.l, Sm (f i))
    (ha : ∀ᶠ i in R.l, Sm (φ i))
    (hd : ∀ i z, HasFDerivAt (φ i) (A i) z)
    (hb : ∀ u, Poly R (fun i ↦ ‖A i u‖))
    (hf : ∀ n : ℕ, Poly R (fun i ↦ ‖iteratedFDeriv ℝ n (f i) (φ i (P.atPt i))‖)) :
    CJets P 0 false (fun i ↦ f i ∘ φ i) := by
  intro m
  induction m generalizing f
  all_goals
    have hr : ∀ᶠ i in R.l, Sm (f i ∘ φ i) := (hs.and ha).mono fun _ h ↦ h.1.comp h.2
    have hv : Grade W 0 false (sample P fun i ↦ f i ∘ φ i) := by
      apply Grade.plain
      simpa only [norm_iteratedFDeriv_zero] using! hf 0
    try exact CBound.start hr hv
  rename_i m ih
  refine CBound.grow hr hv fun u ↦ ?_
  apply (ih (f := fun i ↦ D (A i u) (f i)) (hs.mono fun _ h ↦ D_reg h _)
    (poly_D hs hf (hb u))).congr
  filter_upwards [hs] with i hi
  funext z
  change fderiv ℝ (f i) (φ i z) (A i u) = fderiv ℝ (f i ∘ φ i) z u
  rw [fderiv_comp z (hi.differentiable (by simp) _) (hd ..).differentiableAt,(hd ..).fderiv]
  rfl

theorem lift_poly (hK : Poly R K) (hv : ∀ᶠ i in R.l, ‖v i‖ ≤ 1) (u : Flat d) :
    Poly R (fun i ↦ ‖liftMap (K i) (v i) u‖) := by
  have hk : Poly R (fun i ↦ |K i|) := hK.mono (by simp)
  apply ((Poly.const R |u.1|).add (hk.mul (Poly.const R (‖u.2‖+|u.1|)))).mono
  filter_upwards [hv] with i hi
  rw [abs_of_nonneg (norm_nonneg _)]
  apply le_trans _ (le_abs_self _)
  simp only [liftMap_apply,Prod.norm_def,norm_zero,Real.norm_eq_abs,norm_smul,Pi.add_apply,
    Pi.mul_apply]
  have hu : ‖u.2 - u.1 • v i‖ ≤ ‖u.2‖ + |u.1| := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hi)
  refine max_le (le_add_of_nonneg_right (by positivity)) (max_le (by positivity) ?_)
  exact le_add_of_nonneg_of_le (abs_nonneg _) (mul_le_mul_of_nonneg_left hu (abs_nonneg _))

end Packet

end RobustWave
