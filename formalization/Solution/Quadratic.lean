module

public import Solution.MetricDerivative
public import Mathlib.Analysis.Calculus.MeanValue

/-! A C² maximum test replaced by its smooth quadratic in local coordinates, with a quantified error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

section Model
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A → ℝ} {z : A}

def quadraticPart (f : A → ℝ) (z a : A) :=
  fderiv ℝ f z (a-z) + (1/2:ℝ) * fderiv ℝ (fderiv ℝ f) z (a-z) (a-z)

@[simp] theorem quadraticPart_center (f : A → ℝ) (z : A) : quadraticPart f z z = 0 := by
  simp [quadraticPart]

theorem quadraticPart_smooth (f : A → ℝ) (z : A) :
    ContDiff ℝ ∞ (quadraticPart f z) := by
  have h : ContDiff ℝ ∞ (fun x : A ↦ x-z) := contDiff_id.sub contDiff_const
  exact ((fderiv ℝ f z).contDiff.comp h).add
    (contDiff_const.mul (((fderiv ℝ (fderiv ℝ f) z).contDiff.comp h).clm_apply h))

theorem quadraticPart_deriv (hf : ContDiffAt ℝ 2 f z) (a : A) :
    fderiv ℝ (quadraticPart f z) a = fderiv ℝ f z + fderiv ℝ (fderiv ℝ f) z (a-z) := by
  have he := (hasFDerivAt_id (𝕜 := ℝ) a).sub_const z
  have h1 := (fderiv ℝ f z).hasFDerivAt.comp a he
  have h2 := ((fderiv ℝ (fderiv ℝ f) z).hasFDerivAt.comp a he).clm_apply he
  unfold quadraticPart
  erw [(h1.fun_add (h2.const_mul (1/2))).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,ContinuousLinearMap.comp_apply,id_eq,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply,smul_apply,smul_eq_mul,Function.comp_apply]
  rw [(hf.isSymmSndFDerivAt (by simp)).eq v (a-z)]
  ring

theorem quadraticPart_diff (hf : ContDiffAt ℝ 2 f z) :
    fderiv ℝ (quadraticPart f z) z = fderiv ℝ f z := by
  rw [quadraticPart_deriv hf,sub_self,map_zero,add_zero]

theorem quadraticPart_second (hf : ContDiffAt ℝ 2 f z) (u v : A) :
    fderiv ℝ (fun a ↦ fderiv ℝ (quadraticPart f z) a v) z u =
      fderiv ℝ (fun a ↦ fderiv ℝ f a v) z u := by
  simp only [quadraticPart_deriv hf,add_apply]
  rw [c2_second hf]
  let N := fderiv ℝ (fderiv ℝ f) z
  have he := (N.flip v).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const z)
  exact DFunLike.congr_fun (he.const_add (fderiv ℝ f z v)).fderiv u

/-- The bound holds near z for every positive coefficient. The proof applies
the convex mean-value estimate to f minus the explicit quadratic polynomial. -/
theorem quadraticPart_error (hf : ContDiffAt ℝ 2 f z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 z, |f a - quadraticPart f z a - f z| ≤ ε * ‖a-z‖^2 := by
  let R := f - quadraticPart f z
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have he : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ R x ∧ ‖fderiv ℝ R x‖ ≤ ε * ‖x-z‖ := by
    filter_upwards [hd.isLittleO.bound hε,hf.eventually (by simp)] with x hx hs
    have h1 := hs.differentiableAt (by norm_num)
    have h2 := (quadraticPart_smooth f z).differentiable (by simp) x
    refine ⟨h1.sub h2,?_⟩
    rw [show R = f - quadraticPart f z from rfl,fderiv_sub h1 h2,quadraticPart_deriv hf,← sub_sub]
    exact hx
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  filter_upwards [Metric.ball_mem_nhds z hr] with a ha
  let K := Metric.closedBall z ‖a-z‖
  have hk : K ⊆ Metric.ball z r :=
    Metric.closedBall_subset_ball (by rwa [Metric.mem_ball,dist_eq_norm] at ha)
  have hu : ∀ x ∈ K, ‖fderiv ℝ R x‖ ≤ ε * ‖a-z‖ := by
    intro x hx
    have hx' : ‖x-z‖ ≤ ‖a-z‖ := by rwa [← dist_eq_norm]
    exact (hball x (hk hx)).2.trans (mul_le_mul_of_nonneg_left hx' hε.le)
  have hh := (convex_closedBall z ‖a-z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hball x (hk hx)).1) hu (Metric.mem_closedBall_self (norm_nonneg _))
    (show a ∈ K by rw [Metric.mem_closedBall,dist_eq_norm])
  simpa only [R,Pi.sub_apply,quadraticPart_center,sub_zero,Real.norm_eq_abs,sq,mul_assoc] using hh
end Model

end RobustWave
