module

public import Solution.NormIdentities

/-! Scalar and vector L² estimates on representatives. Every use of an upper L² norm has a finite-norm premise. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section
variable {A E G : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {μ : Measure A} {f : A → E} {g : A → G} {u v : A → ℝ} {C : ℝ}

theorem l2_dominated (hf : AEStronglyMeasurable f μ) (hg : MemLp g 2 μ)
    (hC : 0 ≤ C) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    l2 μ f ≤ C * l2 μ g := by
  have hh : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(C • g) x‖ := by
    simpa only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using h
  have he : l2 μ f ≤ l2 μ (C • g) :=
    ENNReal.toReal_mono (hg.const_smul C).eLpNorm_ne_top (eLpNorm_mono_ae hf hh)
  rwa [l2_smul hg,abs_of_nonneg hC] at he

theorem abs_integral_mul_le_l2 (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ x, u x * v x ∂μ| ≤ l2 μ u * l2 μ v := by
  rw [l2_eq_norm hu,l2_eq_norm hv]
  have he : (∫ x, u x * v x ∂μ) = ⟪hu.toLp u,hv.toLp v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hx'
    simp [hx,hx',mul_comm]
  rw [he]
  exact abs_real_inner_le_norm _ _

theorem l2_norm (hf : MemLp f 2 μ) : l2 μ (fun x ↦ ‖f x‖) = l2 μ f := by
  unfold l2
  rw [eLpNorm_norm _ hf.aestronglyMeasurable]

end

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X}

theorem h1_dom_grad (B : Body d X) (φ : X → Vec n) : l2 B.vol (gradSize B φ) ≤ h1 B φ :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

end RobustWave
