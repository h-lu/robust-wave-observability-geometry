module

public import Solution.InteriorSide
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Localized massive core in the interior Euclidean case. Finite hyperbolic integral with a fixed upper endpoint. Its exact scalar ODE has just one endpoint error. -/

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

def amp (d k : ℕ) (s : ℝ) := sinh s ^ (d-1) * cosh s ^ k

def part (d k : ℕ) (y z : ℂ) (s : ℝ) :=
  (amp d k s : ℂ) * Complex.exp (y-z*(cosh s : ℂ))

def radial (d k : ℕ) (y z : ℂ) :=
  ∫ s in Icc (0:ℝ) 1, part d k y z s

theorem cont (d k : ℕ) (y z : ℂ) : Continuous (part d k y z) := by
  unfold part amp
  fun_prop

theorem int (d k : ℕ) (y z : ℂ) : IntegrableOn (part d k y z) (Icc (0:ℝ) 1) :=
  (cont d k y z).continuousOn.integrableOn_compact isCompact_Icc

theorem deriv_part (d k : ℕ) (y z : ℂ) (s : ℝ) :
    HasDerivAt (fun x ↦ part d k y x s) (-part d (k+1) y z s) z := by
  have h := (((hasDerivAt_id' z).mul_const (cosh s : ℂ)).const_sub y).cexp.const_mul
    (amp d k s : ℂ)
  convert! h using 1
  simp only [part,amp,pow_succ]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem deriv_radial (d k : ℕ) (y z : ℂ) :
    HasDerivAt (radial d k y) (-radial d (k+1) y z) z := by
  have hc : Continuous (fun w : ℂ × ℝ ↦ -part d (k+1) y w.1 w.2) := by
    unfold part amp
    fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hc.continuousOn
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℝ).restrict (Icc (0:ℝ) 1))
    (F := part d k y) (F' := fun z s ↦ -part d (k+1) y z s)
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds z zero_lt_one)
    (.of_forall fun w ↦ (int d k y w).aestronglyMeasurable)
    (int d k y z) (int d (k+1) y z).neg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs w hw ↦ hC (w,s) ⟨hw,hs⟩)
    (integrable_const _)
    (.of_forall fun s w _ ↦ deriv_part d k y w s)
  simpa only [integral_neg] using! hi.2

theorem reg (d k : ℕ) (y : ℂ) : ContDiff ℂ ∞ (radial d k y) :=
  (show Differentiable ℂ (radial d k y) from
    fun z ↦ (deriv_radial d k y z).differentiableAt).contDiff

def endpoint (d : ℕ) (y z : ℂ) (s : ℝ) :=
  (sinh s : ℂ)^d * Complex.exp (y-z*(cosh s : ℂ))

theorem endpoint_deriv (hd : 1 ≤ d) (y z : ℂ) (s : ℝ) : HasDerivAt (endpoint d y z)
    ((d:ℂ)*part d 1 y z s - z*(part d 2 y z s - part d 0 y z s)) s := by
  have hh := (Real.hasDerivAt_sinh s).ofReal_comp
  have hc := (Real.hasDerivAt_cosh s).ofReal_comp
  have he := (hh.pow d).mul (((hc.const_mul z).const_sub y).cexp)
  convert! he using 1
  simp only [part,amp,pow_one,pow_zero,Pi.pow_apply]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one]
  have hsq : (cosh s : ℂ)^2 - (sinh s : ℂ)^2 = 1 := by exact_mod_cast cosh_sq_sub_sinh_sq s
  rw [show (sinh s : ℂ)^d = (sinh s : ℂ)^(d-1)*(sinh s : ℂ) by
    rw [← pow_succ,Nat.sub_add_cancel hd]]
  linear_combination -z*(sinh s : ℂ)^(d-1)*Complex.exp (y-z*(cosh s : ℂ))*hsq

theorem radial_ode (hd : 1 ≤ d) (y z : ℂ) :
    (d:ℂ)*radial d 1 y z - z*(radial d 2 y z - radial d 0 y z) = endpoint d y z 1 := by
  unfold radial
  rw [← integral_sub (int d 2 y z) (int d 0 y z),← integral_const_mul,← integral_const_mul,
    ← integral_sub ((int d 1 y z).const_mul _) (((int d 2 y z).fun_sub (int d 0 y z)).const_mul _),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have hc : Continuous (fun s ↦ (d:ℂ)*part d 1 y z s - z*(part d 2 y z s - part d 0 y z s)) :=
    (continuous_const.mul (cont ..)).sub (continuous_const.mul ((cont ..).sub (cont ..)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ endpoint_deriv hd y z s)
    (hc.intervalIntegrable ..)]
  simp [endpoint, zero_pow (show d ≠ 0 by omega)]

end Kernel
end StarFront

end RobustWave
