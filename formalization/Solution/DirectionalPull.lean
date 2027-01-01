module

public import Solution.LayerCompact
public import Solution.MetricDerivative

/-! Directional first and second derivatives under maps carrying a fixed direction to a constant direction. Symmetry is applied at a smooth point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → E} {x : E} {z : ℕ → E} {a b c k l : E → ℝ}
    {A B C D F G L M N T : ℝ}
local notation "Sm" => ContDiff ℝ ∞

variable {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {T : G' → E} {y : G'} {u : G'} {v : E}

def Carries (T : G' → E) (u : G') (v : E) := Sm T ∧ ∀ y, fderiv ℝ T y u = v

theorem Carries.first (H : Carries T u v) (ha : DifferentiableAt ℝ a (T y)) :
    δ u (a ∘ T) y = δ v a (T y) := by
  rw [δ,δ,fderiv_comp _ ha (H.1.differentiable (by simp) y),ContinuousLinearMap.comp_apply,H.2]

theorem Carries.second (H : Carries T u v) (ha : ContDiffAt ℝ ∞ a (T y)) :
    δ₂ u u (a ∘ T) y = δ₂ v v a (T y) := by
  have he : δ u (a ∘ T) =ᶠ[𝓝 y] (δ v a ∘ T) := by
    filter_upwards [(H.1.continuous.tendsto y).eventually (diff_near ha)] with z hz
    exact H.first hz
  exact (congrArg (fun L : G' →L[ℝ] ℝ ↦ L u) he.fderiv_eq).trans
    (H.first ((δ_regAt ha v).differentiableAt (by simp)))

theorem along_scale (a : E → ℝ) (x v : E) (t : ℝ) :
    δ (t • v) a x = t * δ v a x := by simp [δ]

theorem second_scale (ha : ContDiffAt ℝ ∞ a x) (v : E) (t : ℝ) :
    δ₂ (t • v) (t • v) a x = t^2 * δ₂ v v a x := by
  have h : ContDiffAt ℝ 2 a x := ha.of_le (by simp)
  unfold δ₂ δ
  rw [c2_second h,c2_second h,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem second_pair (ha : ContDiffAt ℝ ∞ a x) (v w : E) (t s : ℝ) :
    δ₂ (t • v+s • w) (t • v+s • w) a x =
      t^2*δ₂ v v a x + 2*t*s*δ₂ v w a x + s^2*δ₂ w w a x := by
  have h : ContDiffAt ℝ 2 a x := ha.of_le (by simp)
  unfold δ₂ δ
  simp only [c2_second h]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [(h.isSymmSndFDerivAt (by norm_num)).eq w v]
  ring

end Layer

end RobustWave
