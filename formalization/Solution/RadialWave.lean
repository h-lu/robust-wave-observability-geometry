module

public import Solution.RadiusDerivative

/-! The eikonal and trace identities for the complex distance. Substitution of the compact radial integral into the actual wave operator. -/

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

theorem square_momentum (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :
    (∑ i : Fin d, momentum p T (0,axis i) w ^ 2) - momentum p T (1,0) w ^ 2 =
      squared p T w := by
  have hh : ∑ i : Fin d, (⟪w.2-p,axis i⟫ : ℝ)^2 = ‖w.2-p‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [axis,EuclideanSpace.inner_single_right]
  simp only [momentum,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,mul_zero,add_zero,
    zero_add,inner_zero_right,one_mul,mul_pow,Complex.I_sq]
  rw [squared,← hh]
  push_cast
  ring

theorem eikonal (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    (∑ i : Fin d, D (0,axis i) (distC p T) w * D (0,axis i) (distC p T) w) -
      D (1,0) (distC p T) w * D (1,0) (distC p T) w = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (ne p hT w))
  simp only [mul_one,mul_sub,Finset.mul_sum,← sq,← mul_pow,clear p hT]
  rw [square_momentum,square p hT]

theorem trace_eq (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    distC p T w * box (distC p T) w = d := by
  have hsq : distC p T * distC p T = squared p T :=
    funext fun x ↦ (sq _).symm.trans (square p hT x)
  have hh := box_mul (distC_reg p hT) (distC_reg p hT) w
  rw [hsq,box_squared,eikonal p hT] at hh
  linear_combination -1/2 * hh

def wave (k : ℕ) (p : Vec d) (T N : ℝ) (w : ℝ × Vec d) :=
  radial d k (N * (T:ℂ)) (N * distC p T w)

theorem wave_reg (k : ℕ) (p : Vec d) (hT : 0 < T) (N : ℝ) : Sm (wave k p T N) :=
  ((reg d k _).restrict_scalars ℝ).comp (contDiff_const.mul (distC_reg p hT))

theorem D_wave (k : ℕ) (p : Vec d) (hT : 0 < T) (N : ℝ) (u : ℝ × Vec d) :
    D u (wave k p T N) = (fun w ↦ -(N:ℂ) * (wave (k+1) p T N * D u (distC p T)) w) := by
  funext w
  have hd := ((distC_reg p hT).differentiable (by simp) w).hasFDerivAt.const_mul (N:ℂ)
  have he := (deriv_radial d k (N * (T:ℂ)) _).comp_hasFDerivAt w hd
  apply (DFunLike.congr_fun he.fderiv u).trans
  simp only [smul_apply,smul_eq_mul,wave,D,Pi.mul_apply]
  ring

theorem D_wave₂ (k : ℕ) (p : Vec d) (hT : 0 < T) (N : ℝ) (u w : ℝ × Vec d) :
    D u (D u (wave k p T N)) w =
      (N:ℂ)^2 * wave (k+2) p T N w * (D u (distC p T) w * D u (distC p T) w) -
        N * wave (k+1) p T N w * D u (D u (distC p T)) w := by
  have h₁ := wave_reg (k+1) p hT N
  have h₂ := D_reg (distC_reg p hT) u
  rw [D_wave k p hT,D_scale (F := wave (k+1) p T N * D u (distC p T)) (h₁.mul h₂),
    D_mul h₁ h₂,D_wave _ p hT]
  simp only [Pi.add_apply,Pi.mul_apply]
  ring

theorem box_wave (k : ℕ) (p : Vec d) (hT : 0 < T) (N : ℝ) (w : ℝ × Vec d) :
    box (wave k p T N) w =
      (N:ℂ)^2 * wave (k+2) p T N w - N * wave (k+1) p T N w * box (distC p T) w := by
  simp only [box,D_wave₂ k p hT,Finset.sum_sub_distrib,← Finset.mul_sum]
  linear_combination (N:ℂ)^2 * wave (k+2) p T N w * (eikonal p hT w)

theorem equation (hd : 1 ≤ d) (p : Vec d) (hT : 0 < T) (N : ℝ) (w : ℝ × Vec d) :
    box (wave 0 p T N) w - (N:ℂ)^2 * wave 0 p T N w =
    -(N:ℂ) * (distC p T w)⁻¹ * endpoint d (N * (T:ℂ)) (N * distC p T w) 1 := by
  have hh := radial_ode hd (N*(T:ℂ)) (N * distC p T w)
  rw [box_wave _ _ hT, ← hh,← trace_eq p hT w]
  simp only [wave]
  field_simp [ne p hT w]
  ring

end Kernel
end StarFront

end RobustWave
