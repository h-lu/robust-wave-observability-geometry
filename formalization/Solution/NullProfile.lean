module

public import Solution.ApertureCut

/-! Complex travelling profiles on null hyperplanes. Both orientations and both frequency signs are retained. -/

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

open Beam

def ray (e : Vec d) (H : ℝ → ℂ) := H ∘ covector e

theorem ray_reg {H : ℝ → ℂ} (e : Vec d) (h : Sm H) : Sm (ray e H) :=
  h.comp (covector e).contDiff

theorem ray_D {H : ℝ → ℂ} (h : Sm H) (e : Vec d) (w z : ℝ × Vec d) :
    D w (ray e H) z = ↑(covector e w) * deriv H (covector e z) := by
  rw [D,ray,fderiv_comp _ (h.differentiable (by simp) _) (covector e).differentiableAt,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv,
    Complex.real_smul]

theorem ray_DD {H : ℝ → ℂ} (h : Sm H) (e : Vec d) (w z : ℝ × Vec d) :
    D w (D w (ray e H)) z = ↑(covector e w)^2 * deriv (deriv H) (covector e z) := by
  have hd := (contDiff_infty_iff_deriv.mp h).2
  have he : D w (ray e H) = (fun _ ↦ (covector e w : ℂ)) * ray e (deriv H) := funext (ray_D h e w)
  rw [he,D_mul contDiff_const (ray_reg e hd)]
  simp only [Pi.add_apply,Pi.mul_apply,ray_D hd]
  simp [D]
  ring

theorem ray_box {H : ℝ → ℂ} (h : Sm H) (he : ‖e‖ = 1) (z : ℝ × Vec d) :
    box (ray e H) z = 0 := by
  have hs : (∑ i, (e i : ℂ)^2) = 1 := by
    exact_mod_cast (show (∑ i, e i ^2) = 1 by rw [← vec_sq,he,one_pow])
  simp only [box,ray_DD h,cov_space,cov_time,← Finset.sum_mul,hs]
  push_cast
  ring

def signal (ρ s : ℝ) : ℂ := Complex.exp (↑(-ρ*s) * Complex.I)

theorem signal_reg (ρ : ℝ) : Sm (signal ρ) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

theorem signal_d (ρ s : ℝ) :
    HasDerivAt (signal ρ) (-(ρ : ℂ)*Complex.I*signal ρ s) s := by
  have hd := ((((hasDerivAt_id' s).const_mul (-ρ)).ofReal_comp).mul_const Complex.I).cexp
  convert hd using 1
  · rfl
  simp [signal]
  ring

def waveProfile (a : ℝ → ℝ) (ρ : ℝ) := cx a * signal ρ

theorem wave_reg {a : ℝ → ℝ} (h : Sm a) (ρ : ℝ) : Sm (waveProfile a ρ) :=
  (cx_reg h).mul (signal_reg ρ)

theorem wave_D {a : ℝ → ℝ} (h : Sm a) (ρ s : ℝ) :
    deriv (waveProfile a ρ) s = (↑(deriv a s) - (ρ : ℂ)*Complex.I*↑(a s)) * signal ρ s := by
  rw [waveProfile,deriv_mul ((cx_reg h).differentiable (by simp) _)
    ((signal_reg ρ).differentiable (by simp) _),(signal_d _ _).deriv]
  have hd : deriv (cx a) s = ↑(deriv a s) :=
    (h.differentiable (by simp) s).hasDerivAt.ofReal_comp.deriv
  rw [hd,cx]
  ring

def aligned (e ξ : Vec d) (ρ : ℝ) := ‖e‖ = 1 ∧ ρ • e = (2*π) • ξ

def phase (ρ t : ℝ) := signal ρ (-t)

theorem phase_norm (ρ t : ℝ) : ‖phase ρ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem aligned.phase_eq (h : aligned e ξ ρ) (t : ℝ) (x : Vec d) :
    signal ρ (covector e (t,x)) = phase ρ t * osc ξ x := by
  have hh := congrArg (fun y ↦ ⟪x,y⟫) h.2
  simp only [inner_smul_right,real_inner_comm e x] at hh
  rw [phase,signal,signal,osc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,covector_apply]
  congr 3
  dsimp
  linarith


end Aperture

end RobustWave
