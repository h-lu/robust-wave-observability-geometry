module

public import Solution.ComplexRadius

/-! Differentiate the complex square identity over real spacetime. The Minkowski sign is in the time component of the squared phase. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
namespace Kernel
open Real
variable {d k j : ℕ} {y z : ℂ} {s t r a b N : ℝ} {p x : Vec d}
variable {T : ℝ} {w u : ℝ × Vec d}

open Aperture
local notation "Sm" => ContDiff ℝ ∞

def momentum (p : Vec d) (T : ℝ) (u w : ℝ × Vec d) :=
  clock T w.1 * (u.1 * Complex.I) + (⟪w.2-p,u.2⟫ : ℝ)

theorem clock_reg (T : ℝ) :
    Sm (fun x : ℝ × Vec d ↦ clock T x.1) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

theorem clock_der (T : ℝ) (u : ℝ × Vec d) :
    D u (fun x ↦ clock T x.1) = (fun _ ↦ (u.1:ℂ) * Complex.I) := by
  funext w
  have he := (((Complex.ofRealCLM.hasFDerivAt.comp w
    (hasFDerivAt_fst (𝕜 := ℝ) (p := w))).mul_const Complex.I).const_add (T:ℂ))
  rw [mul_comm (u.1:ℂ)]
  exact DFunLike.congr_fun he.fderiv u

theorem D_scale {F : ℝ × Vec d → ℂ} (hf : Sm F) (z : ℂ) (u : ℝ × Vec d) :
    D u (fun w ↦ z * F w) = (fun w ↦ z * D u F w) := by
  funext w
  exact DFunLike.congr_fun (((hf.differentiable (by simp) w).hasFDerivAt.const_mul z).fderiv) u

theorem D_right {F : ℝ × Vec d → ℂ} (hf : Sm F) (z : ℂ) (u : ℝ × Vec d) :
    D u (fun w ↦ F w * z) = (fun w ↦ D u F w * z) := by
  funext w
  rw [mul_comm _ z]
  exact DFunLike.congr_fun (((hf.differentiable (by simp) w).hasFDerivAt.mul_const z).fderiv) u

theorem D_squared (p : Vec d) (T : ℝ) (u : ℝ × Vec d) :
    D u (squared p T) = (fun w ↦ 2 * momentum p T u w) := by
  let f := fun x : ℝ × Vec d ↦ clock T x.1
  let g := fun x : ℝ × Vec d ↦ ‖x.2-p‖^2
  have hf : Sm f := clock_reg _
  have hg : Sm g := (contDiff_snd.sub contDiff_const).norm_sq ℝ
  have hs : squared p T = f*f + cx g := by ext; simp [squared,f,g,cx,sq]
  rw [hs,D_add (show Sm (f*f) from hf.mul hf) (cx_reg hg),D_mul hf hf,D_cx hg]
  funext w
  have he : Layer.δ u g w = 2*⟪w.2-p,u.2⟫ := (shifted_norm p w u).first
  have ht : D u f w = u.1 * Complex.I := congrFun (clock_der T u) w
  simp only [Pi.add_apply,Pi.mul_apply,cx,he,ht,momentum]
  unfold f
  push_cast
  ring

theorem D_momentum (p : Vec d) (T : ℝ) (u : ℝ × Vec d) :
    D u (momentum p T u) = (fun _ ↦ ((‖u.2‖^2-u.1^2 : ℝ):ℂ)) := by
  let f := fun x : ℝ × Vec d ↦ clock T x.1 * (u.1*Complex.I)
  let g := fun x : ℝ × Vec d ↦ ⟪x.2-p,u.2⟫
  have hf : Sm f := (clock_reg T).mul contDiff_const
  have hg : Sm g := (contDiff_snd.sub contDiff_const).inner ℝ contDiff_const
  change D u (f+cx g) = _
  rw [D_add hf (cx_reg hg),D_cx hg]
  funext w
  have h₁ : D u f w = (u.1*Complex.I)*(u.1*Complex.I) := by
    unfold f
    rw [D_right (clock_reg T),clock_der]
  have h₂ : Layer.δ u g w = ‖u.2‖^2 := by
    simp only [Layer.δ,g]
    rw [((((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const p).inner ℝ
      (hasFDerivAt_const u.2 w))).fderiv]
    simp [fderivInnerCLM_apply]
  simp only [Pi.add_apply,h₁,cx,h₂]
  push_cast
  rw [mul_mul_mul_comm,Complex.I_mul_I]
  ring

theorem box_squared (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :
    box (squared p T) w = 2*(d+1) := by
  have hr (u : ℝ × Vec d) : Sm (momentum p T u) :=
    ((clock_reg T).mul contDiff_const).add (cx_reg
      ((contDiff_snd.sub contDiff_const).inner ℝ contDiff_const))
  have ha (i : Fin d) : ‖axis i‖ = 1 := by simp [axis]
  simp only [box,D_squared,D_scale (hr _), D_momentum,ha]
  simp
  ring

theorem clear (p : Vec d) (hT : 0 < T) (u w : ℝ × Vec d) :
    distC p T w * D u (distC p T) w = momentum p T u w := by
  have hsq : distC p T * distC p T = squared p T :=
    funext fun x ↦ (sq _).symm.trans (square p hT x)
  have hh := congrFun (congrArg (D u) hsq) w
  rw [D_mul (distC_reg p hT) (distC_reg p hT),D_squared,
    Pi.add_apply,Pi.mul_apply] at hh
  exact mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) (by rw [two_mul]; exact hh)

theorem D_distC (p : Vec d) (hT : 0 < T) (u : ℝ × Vec d) :
    D u (distC p T) = (fun w ↦ (distC p T w)⁻¹ * momentum p T u w) :=
  funext fun w ↦ by rw [← clear p hT u w,inv_mul_cancel_left₀ (ne p hT w)]

end Kernel
end StarFront

end RobustWave
