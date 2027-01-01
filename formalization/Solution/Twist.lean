module

public import Solution.LayerPeriod

/-! The first and mixed second derivative of the exponentially corrected wave at a point. Smoothness is only required locally. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞

variable {x : E}

theorem δ_regAt (ha : ContDiffAt ℝ ∞ a x) (v : E) : ContDiffAt ℝ ∞ (δ v a) x :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem diff_near (ha : ContDiffAt ℝ ∞ a x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y :=
  ((ha.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono
    fun _ h ↦ h.differentiableAt_one

def twist (a b : E → ℝ) : E → ℝ := fun z ↦ Real.exp (a z) * b z

theorem δ_twist (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : E) :
    δ v (twist a b) x = Real.exp (a x) * (δ v b x + b x * δ v a x) := by
  change fderiv ℝ ((fun z ↦ Real.exp (a z))*b) x v = _
  simp only [δ,fderiv_mul ha.exp hb,fderiv_exp ha,add_apply,smul_apply,smul_eq_mul]
  ring

theorem δ₂_twist (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (u v : E) :
    δ₂ u v (twist a b) x = Real.exp (a x) *
      (δ₂ u v b x + δ u b x * δ v a x + δ v b x * δ u a x +
        b x * (δ₂ u v a x + δ u a x * δ v a x)) := by
  have he : δ v (twist a b) =ᶠ[𝓝 x] twist a (δ v b + b*δ v a) := by
    filter_upwards [diff_near ha,diff_near hb] with y ha' hb'
    exact δ_twist ha' hb' _
  have A := ha.differentiableAt (by simp)
  have B := hb.differentiableAt (by simp)
  have C := (δ_regAt ha v).differentiableAt (by simp)
  have D := (δ_regAt hb v).differentiableAt (by simp)
  have h : δ₂ u v (twist a b) x = δ u (twist a (δ v b + b*δ v a)) x :=
    congrArg (fun T : E →L[ℝ] ℝ ↦ T u) he.fderiv_eq
  rw [h,δ_twist A (D.add (B.mul C))]
  simp only [δ₂,Pi.add_apply,Pi.mul_apply,δ,fderiv_add D (B.mul C),fderiv_mul B C,
    add_apply,smul_apply,smul_eq_mul]
  ring

theorem δ_scaleAt (ha : Sm a) (hb : ContDiffAt ℝ ∞ b x) (hz : δ v a = 0) :
    δ v (a*b) x = a x * δ v b x := by
  have h := congrFun hz x
  unfold δ at *
  simp only [fderiv_mul (ha.differentiable (by simp) x) (hb.differentiableAt (by simp)),
    add_apply,smul_apply,smul_eq_mul,h,Pi.zero_apply,mul_zero,add_zero]

theorem δ₂_scaleAt (ha : Sm a) (hb : ContDiffAt ℝ ∞ b x) (hu : δ u a = 0) (hv : δ v a = 0) :
    δ₂ u v (a*b) x = a x * δ₂ u v b x := by
  have he : δ v (a*b) =ᶠ[𝓝 x] a*δ v b := by
    filter_upwards [diff_near hb] with y hy
    have h := congrFun hv y
    unfold δ at *
    simp only [fderiv_mul (ha.differentiable (by simp) y) hy,add_apply,smul_apply,
      Pi.mul_apply,smul_eq_mul,h,Pi.zero_apply,mul_zero,add_zero]
  exact (congrArg (fun T : E →L[ℝ] ℝ ↦ T u) he.fderiv_eq).trans
    (δ_scaleAt ha (δ_regAt hb v) hu)

end Layer

end RobustWave
