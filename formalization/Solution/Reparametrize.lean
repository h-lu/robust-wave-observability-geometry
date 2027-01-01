module

public import Solution.OpenSigns
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Scalar postcomposition on a Riemannian product chart, with the covariant Hessian term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {H E F W G : Set (ℝ × X)}
    {p : X} {b t : ℝ} {ρ : Vec d → ℝ}

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {x : X} {y : Vec d}
variable {z : ℝ × X} {f g : ℝ × X → ℝ}

section Real
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {φ : ℝ → ℝ} {u : A → ℝ} {w : A}

theorem post_deriv (hφ : ContDiffAt ℝ 2 φ (u w)) (hu : ContDiffAt ℝ 2 u w)
    (v : A) : fderiv ℝ (φ ∘ u) w v = deriv φ (u w) * fderiv ℝ u w v := by
  rw [fderiv_comp w (hφ.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]

theorem post_second (hφ : ContDiffAt ℝ 2 φ (u w)) (hu : ContDiffAt ℝ 2 u w)
    (v : A) : fderiv ℝ (fun a ↦ fderiv ℝ (φ ∘ u) a v) w v =
      deriv (deriv φ) (u w) * (fderiv ℝ u w v)^2 +
      deriv φ (u w) * fderiv ℝ (fun a ↦ fderiv ℝ u a v) w v := by
  have h : DifferentiableAt ℝ (deriv φ) (u w) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  rw [c2_chain hφ hu]
  simp only [fderiv_eq_deriv_mul,deriv_mul_const h]
  ring
end Real

variable {φ : ℝ → ℝ} {u : ℝ × Vec d → ℝ} {w : ℝ × Vec d}

theorem post_hess (B : Body d X) (p : X) (hφ : ContDiffAt ℝ 2 φ (u w))
    (hu : ContDiffAt ℝ 2 u w) (v : ℝ × Vec d) :
    hess B p (φ ∘ u) w v v =
      deriv (deriv φ) (u w) * (fderiv ℝ u w v)^2 + deriv φ (u w) * hess B p u w v v := by
  rw [hess,post_second hφ hu,post_deriv hφ hu,hess]
  ring

theorem LightAt.post (hl : LightAt B p u w) (hφ : ContDiffAt ℝ 2 φ (u w))
    (hu : ContDiffAt ℝ 2 u w) (hp : 0 < deriv φ (u w)) (hn : 0 ≤ deriv (deriv φ) (u w)) :
    LightAt B p (φ ∘ u) w := by
  intro v hv
  rw [post_hess B p hφ hu]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hn (sq_nonneg _)) (mul_pos hp (hl _ hv))

omit [MeasurableSpace X] in
theorem local_center (p : X) (f : ℝ × X → ℝ) (t : ℝ) :
    localField p f (t,chartAt (Vec d) p p) = f (t,p) := by
  simp [localField]

theorem Inward.post (hi : Inward B f z)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hφ : ContDiffAt ℝ 2 φ (f z)) (hp : 0 < deriv φ (f z)) :
    Inward B (φ ∘ f) z := by
  have he : localField z.2 f (coord (d := d) z.2 z) = f z := local_center z.2 f z.1
  rw [← he] at hφ hp
  intro ρ hρ
  exact (post_deriv hφ hf _).trans_lt (mul_neg_of_pos_of_neg hp (hi ρ hρ))

theorem Lit.post (hl : Lit B f z)
    (hf : ContDiffAt ℝ 2 (localField z.2 f) (coord (d := d) z.2 z))
    (hφ : ContDiffAt ℝ 2 φ (f z)) (hp : 0 < deriv φ (f z))
    (hn : 0 ≤ deriv (deriv φ) (f z)) :
    Lit B (φ ∘ f) z := by
  have he : localField z.2 f (coord (d := d) z.2 z) = f z := local_center z.2 f z.1
  rw [← he] at hφ hp hn
  exact LightAt.post hl hφ hf hp hn

end RobustWave
