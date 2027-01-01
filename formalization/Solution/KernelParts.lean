module

public import Solution.KernelAction
public import Solution.OrbitAcceleration

/-! Two integrations by parts, commutation with bounded maps, and the exact auxiliary equation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}
variable {ρ : Window}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {u w : ℝ → V}


theorem map_pour (H : V →L[ℝ] W) (v : Bool) (hf : Sm f) (hu : Continuous u)
    (hc : HasCompactSupport u) (t : ℝ) :
    H (pour v f u t) = pour v f (H ∘ u) t := by
  rw [pour,← H.integral_comp_comm (section_int v hf hu hc t)]
  simp only [map_smul,Function.comp_apply,pour]

omit [CompleteSpace V]
theorem pour_sub (v : Bool) (hf : Sm f) (hu : Continuous u) (hc : HasCompactSupport u)
    (hw : Continuous w) (hd : HasCompactSupport w) (t : ℝ) :
    pour v f (u-w) t = pour v f u t - pour v f w t := by
  rw [pour,pour,pour,←integral_sub (section_int v hf hu hc t) (section_int v hf hw hd t)]
  simp only [Pi.sub_apply,smul_sub]

theorem parts (v : Bool) (hf : Sm f) (hu : Sm u) (hc : HasCompactSupport u) (t : ℝ) :
    pour v f (deriv u) t = - pour v (D ξ f) u t :=
  integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L:=ContinuousLinearMap.lsmul ℝ ℝ) (fun s _ ↦ space_D v hf t s)
    (fun s _ ↦ ((hu.differentiable (by simp)) s).hasDerivAt)
    (section_int v hf (contDiff_infty_iff_deriv.mp hu).2.continuous hc.deriv t)
    (section_int v (D_reg hf ξ) hu.continuous hc t) (section_int v hf hu.continuous hc t)

theorem parts_twice (v : Bool) (hf : Sm f) (hu : Sm u) (hc : HasCompactSupport u) (t : ℝ) :
    pour v f (Modes.boost u) t = -pour v (D ξ (D ξ f)) u t := by
  have he : pour v f (Modes.boost u) t = -pour v f (deriv (deriv u)) t := by
    simp [pour,Modes.boost,integral_neg]
  rw [he,parts v hf (contDiff_infty_iff_deriv.mp hu).2 hc.deriv t,
    parts v (D_reg hf ξ) hu hc t,neg_neg]

theorem pour_boost (v : Bool) (hf : Sm f) (hu : Continuous u) (hc : HasCompactSupport u) (t : ℝ) :
    Modes.boost (pour v f u) t = -pour v (D θ (D θ f)) u t := by
  rw [Modes.boost,show deriv (pour v f u) = _ from funext fun s ↦
    (action_derivative v hf hu hc s).deriv,(action_derivative v (D_reg hf _) hu hc t).deriv]

theorem one_dimensional (h : 0 < T) (N : ℝ) (v : Bool) (z : E) :
    read v (D ξ (D ξ (wave 0 0 T N)) z) - read v (D θ (D θ (wave 0 0 T N)) z)
      - N^2 * read v (wave 0 0 T N z) = read v (residue T N z) := by
  rw [← residual_eq h]
  have he (a : ℂ) : (N:ℂ)^2 * a = (N^2:ℝ) • a := by
    rw [Complex.real_smul];push_cast;rfl
  simp only [Aperture.box,Fin.sum_univ_one,he,map_sub,map_smul,smul_eq_mul]

end Transmute

end RobustWave
