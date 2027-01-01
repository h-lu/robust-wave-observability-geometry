module

public import Solution.Jets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth radial profile for the exponential estimate of §13.2, also at the center. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}

variable {k q : ℝ}

/-- 0<k<1 regularizes the radius, keeping the wall exactly at one. -/
def rho (k q : ℝ) := Real.sqrt (1+k*(q-1))
def radial (k q : ℝ) := Real.exp (rho k q) * (1-rho k q)

theorem rho_pos (hk : k ∈ Ioo (0:ℝ) 1) (hq : 0 ≤ q) : 0 < rho k q :=
  Real.sqrt_pos.mpr (by nlinarith [hk.1,hk.2])

theorem rho_deriv (k q : ℝ) (hp : 0 < rho k q) :
    HasDerivAt (rho k) (k / (2*rho k q)) q := by
  have h : 0 < 1+k*(q-1) := Real.sqrt_pos.mp hp
  unfold rho
  simpa only [mul_one] using
    (((((hasDerivAt_id' q).sub_const 1).const_mul k).const_add 1).sqrt h.ne')

theorem radial_reg (k q : ℝ) (hp : 0 < rho k q) : ContDiffAt ℝ 2 (radial k) q := by
  have h : 0 < 1+k*(q-1) := Real.sqrt_pos.mp hp
  have hc : ContDiffAt ℝ 2 (rho k) q :=
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).sqrt h.ne'
  exact hc.exp.mul (contDiffAt_const.sub hc)

theorem radial_deriv (k q : ℝ) (hp : 0 < rho k q) :
    deriv (radial k) q = -k/2 * Real.exp (rho k q) := by
  have hd := rho_deriv k q hp
  rw [show radial k = fun s ↦ Real.exp (rho k s) * (1 - rho k s) from rfl,
    (hd.exp.fun_mul (hd.const_sub 1)).deriv]
  field_simp
  ring

theorem radial_second (k q : ℝ) (hp : 0 < rho k q) :
    deriv (deriv (radial k)) q = (-k/2) * (Real.exp (rho k q) * (k / (2*rho k q))) := by
  have hd := rho_deriv k q hp
  apply HasDerivAt.deriv
  refine (hd.exp.const_mul (-k/2)).congr_of_eventuallyEq ?_
  exact (hd.continuousAt.eventually (lt_mem_nhds hp)).mono fun s hs ↦ radial_deriv k s hs

theorem radial_along (hk : k ∈ Ioo (0:ℝ) 1) (z w : ℝ × Vec 2) :
    let r := rho k (‖z.2‖^2)
    let Y := ⟪z.2,w.2⟫
    Along (fun a ↦ radial k (‖a.2‖^2)) z w
      (-k*Real.exp r*Y) (-k*Real.exp r*(‖w.2‖^2 + k*Y^2/r)) := by
  have hp := rho_pos hk (sq_nonneg ‖z.2‖)
  refine ((Along.normSquare z w).post (radial_reg _ _ hp)).eq ?_ ?_
  · rw [radial_deriv _ _ hp]
    ring
  · rw [radial_second _ _ hp,radial_deriv _ _ hp]
    ring

theorem radial_bounds (hk : k ∈ Ico (1/2:ℝ) 1) (hx : ‖x‖ ≤ 1) :
    (1 - ‖x‖^2)/4 ≤ radial k (‖x‖^2) ∧
      radial k (‖x‖^2) ≤ Real.exp 1 * (1-‖x‖) := by
  have hk' : k ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hk.1],hk.2⟩
  let r := rho k (‖x‖^2)
  have hr : 0 < r := rho_pos hk' (sq_nonneg _)
  have hn : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  have hsq : r ^ 2 = 1+k*(‖x‖^2-1) := Real.sq_sqrt (Real.sqrt_pos.mp hr).le
  have hr1 : r ≤ 1 := by nlinarith [hk'.1]
  have hrx : ‖x‖ ≤ r := by nlinarith [hk.2]
  change _ ≤ Real.exp r * (1-r) ∧ Real.exp r * (1-r) ≤ _
  constructor
  · have hl : (1 - ‖x‖^2)/4 ≤ 1-r := by
      nlinarith [hk.1, sq_nonneg (1-r)]
    exact hl.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_exp hr.le))
  · exact mul_le_mul (Real.exp_le_exp.mpr hr1) (by linarith) (by linarith) (Real.exp_pos _).le

end DiskUpper

end RobustWave
