module

public import Solution.TransportSeries

/-! Telescoping the transport hierarchy before returning to physical variables. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

open Aperture
variable {F G : Profile d}

theorem derivP_add (hF : Sm F) (hG : Sm G) (u : Flat d) :
    derivP u (F+G) = derivP u F + derivP u G := by
  funext x
  simp only [derivP,D_add hF hG,Pi.add_apply]

theorem derivP_scale (hF : Sm F) (u : Flat d) (c : ℂ) :
    derivP u (fun x ↦ c * F x) = fun x ↦ c * derivP u F x := by
  funext x
  simp only [derivP,D_cmul hF]

theorem squareP_add (hF : Sm F) (hG : Sm G) (x : Domain d) :
    squareP (F+G) x = squareP F x + squareP G x := by
  simp only [squareP,derivP_add hF hG,derivP_add (derivP_reg hF _) (derivP_reg hG _),
    Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem squareP_scale (hF : Sm F) (c : ℂ) (x : Domain d) :
    squareP (fun y ↦ c * F y) x = c * squareP F x := by
  simp only [squareP,derivP_scale hF,derivP_scale (derivP_reg hF _),← Finset.mul_sum,mul_sub]

theorem seed_dt (x : Domain d) : D (timeDir d) (seed d) x = 0 := by
  have hs : HasDerivAt (fun t : ℝ ↦ (t,x.2)) (timeDir d) x.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have h : Sm (seed d) := term_reg d 0
  have hh := (h.differentiable (by simp) (x.1,x.2)).hasFDerivAt.comp_hasDerivAt x.1 hs
  exact hh.unique (hasDerivAt_const x.1 (seed d x))

theorem series_error (k : ℕ) {l K w : ℝ} (h : 2 * w * l = K^2) (x : Domain d) :
    (K:ℂ)^2 * squareP (series d k l) x +
      2 * Complex.I * w * D (timeDir d) (series d k l) x =
    (K:ℂ)^2 * l^k * squareP (term d k) x := by
  have hh : 2 * (w:ℂ) * l = (K:ℂ)^2 := by exact_mod_cast h
  induction k with
  | zero => simp [series_zero,term_zero,seed_dt]
  | succ k ih =>
    have hr : Sm (fun x ↦ (l:ℂ)^(k+1) * term d (k+1) x) :=
      contDiff_const.mul (term_reg ..)
    have hs : D (timeDir d) (term d (k+1)) x = Complex.I * squareP (term d k) x := by
      rw [term_succ,D_next (term_reg ..)]
    simp only [series_succ,squareP_add (series_reg ..) hr,squareP_scale (term_reg ..),
      D_add (series_reg ..) hr,Pi.add_apply,D_cmul (term_reg ..),hs]
    linear_combination ih - (l:ℂ)^k * squareP (term d k) x * hh +
      2*w*(l:ℂ)^k*l*squareP (term d k) x * Complex.I_sq

end Packet

end RobustWave
