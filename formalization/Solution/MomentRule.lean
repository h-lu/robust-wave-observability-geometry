module

public import Solution.FiberAverage

/-! The directional derivative of a fiber moment only involves two moments of first derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Divide

open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y v u : E} {s : ℝ} {F : E × ℝ → ℝ} {f g : E → ℝ}
    {m n : ℕ} {l : E →L[ℝ] ℝ}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞

namespace Fiber
variable (J : Fiber E)


theorem df_point (x u : E) (s : ℝ) :
    fderiv ℝ J.point (x,s) (u,0) = u + ((s-1)*J.linear u) • J.vec := by
  have hid := hasFDerivAt_id (𝕜:=ℝ) (x,s)
  have hh := J.linear.hasFDerivAt.comp (x,s) (hid.fst.sub_const J.origin)
  have ha := hid.fst.add (((hid.snd.sub_const 1).mul hh).smul_const J.vec)
  rw [show fderiv ℝ J.point (x,s) = _ from ha.fderiv]
  change u + ((s-1)*J.linear u + J.height x * 0) • J.vec = _
  rw [mul_zero,add_zero]

theorem df_layer (hf : Sm f) (m : ℕ) (u : E) (x : E) (s : ℝ) :
    δ (u,0) (J.layer m f) (x,s) = J.layer m (δ u f) (x,s) +
      J.linear u * J.layer (m+1) (δ J.vec f) (x,s) := by
  have he : δ u (fun y ↦ J.layer m f (y,s)) x = δ (u,0) (J.layer m f) (x,s) := by
    have hh := ((J.layer_reg hf m).differentiable (by simp) (x,s)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) x s)
    exact DFunLike.congr_fun hh.fderiv u
  have hp := (J.point_reg.differentiable (by simp) (x,s)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) x s)
  have hc := ((hf.differentiable (by simp) _).hasFDerivAt.comp x hp).const_mul ((s-1)^m)
  rw [←he,δ,show fderiv ℝ (fun y ↦ J.layer m f (y,s)) x = _ from hc.fderiv]
  change (s-1)^m * fderiv ℝ f (J.point (x,s)) (fderiv ℝ J.point (x,s) (u,0)) = _
  rw [J.df_point,map_add,map_smul,smul_eq_mul]
  simp only [layer,δ,pow_succ]
  ring

theorem df_mean (hf : Sm f) (m : ℕ) (u : E) :
    δ u (J.mean m f) = J.mean m (δ u f) + J.linear u • J.mean (m+1) (δ J.vec f) := by
  ext x
  have hi (k : ℕ) (v : E) : IntegrableOn (fun s ↦ J.layer k (δ v f) (x,s)) (Ioc 0 1) :=
    (((J.layer_reg (δ_reg hf v) k).continuous.comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  unfold mean
  rw [av_df (J.layer_reg hf m)]
  simp only [av,J.df_layer hf,integral_add (hi _ _) ((hi _ _).const_mul _),integral_const_mul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
end Fiber

end Rays.Divide

end RobustWave
