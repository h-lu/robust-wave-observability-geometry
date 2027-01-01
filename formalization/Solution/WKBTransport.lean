module

public import Solution.Spreading

/-! The transport solver with an arbitrary real source, arbitrary transverse trace and fixed ray coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}


def integrand (A : Profile d) (J : Env d × ℝ) := A (T.visit J) / 2 * exp (prim T.damp J)
def solution (a : Site d → ℝ) (A : Profile d) (J : Env d × ℝ) :=
  T.factor J * (a J.1.2.2 + prim (T.integrand A) J)
def solve (a : Site d → ℝ) (A : Profile d) : Profile d := T.solution a A ∘ T.stop

theorem integrand_reg (hA : Sm A) : Sm (T.integrand A) :=
  ((hA.comp T.visit_reg).div_const _).mul (contDiff_exp.comp (prim_reg T.damp_reg))

theorem solution_reg (ha : Sm a) (hA : Sm A) : Sm (T.solution a A) :=
  T.factor_reg.mul ((ha.comp contDiff_fst.snd.snd).add (prim_reg (T.integrand_reg hA)))

theorem solve_reg (ha : Sm a) (hA : Sm A) : Sm (T.solve a A) :=
  (T.solution_reg ha hA).comp T.stop_reg

theorem solution_deriv (a : Site d → ℝ) (hA : Sm A) (Y : Env d) (s : ℝ) :
    HasDerivAt (fun t ↦ T.solution a A (Y,t))
      (A (T.visit (Y,s)) / 2 - T.damp (Y,s) * T.solution a A (Y,s)) s := by
  have hh := (T.factor_deriv Y s).mul
    ((prim_deriv (T.integrand_reg hA) Y s).const_add (a Y.2.2))
  have he : T.factor (Y,s) * T.integrand A (Y,s) = A (T.visit (Y,s)) / 2 := by
    unfold integrand factor
    rw [mul_left_comm,←exp_add,neg_add_cancel,exp_zero,mul_one]
  convert hh using 1
  · rfl
  rw [he]
  unfold solution
  ring

theorem solve_trace (a : Site d → ℝ) (A : Profile d) (h : T.span Y.2.1 = 0) :
    T.solve a A Y = a Y.2.2 := by simp [solve,stop,h,solution,T.factor_zero,origin]

theorem solve_zero (a : Site d → ℝ) (Y : Env d) :
    T.solve a 0 Y = T.factor (T.stop Y) * a Y.2.2 := by
  have he (x : Env d) (s : ℝ) : prim (T.integrand 0) (x,s) = 0 :=
    prim_vanish (fun t ↦ by simp [integrand]) s
  simp [solve,solution,stop,origin,he]

variable {T}
theorem Good.transport (hg : T.Good ξ z u) (ha : Sm a) (hA : Sm A) (p : Knobs) (y₀ : Site d) :
    T.op.transport (T.phi ξ) (T.lift (T.solve a A) p ξ y₀) z = A (T.place p ξ y₀ z) := by
  let Y := T.place p ξ y₀ z
  have hd : T.damp (T.stop Y) = T.op.box (T.phi ξ) z / 2 := by
    rw [damp,show T.visit (T.stop Y) = Y from hg.recover p y₀]
    rfl
  have h := hg.pull (p := p) (y₀ := y₀) (T.solution_reg ha hA)
    (T.solution_deriv a hA (T.origin Y) (T.span (ξ,z)))
  change T.op.form _ (T.lift (T.solve a A) p ξ y₀) z =
    A (T.visit (T.stop Y))/2 - T.damp (T.stop Y) * T.solve a A Y at h
  rw [hd,show T.visit (T.stop Y) = Y from hg.recover p y₀] at h
  rw [Operator.transport,h]
  change _ * T.solve a A Y + _ = A Y
  ring

end Tube

end Rays.Waves

end RobustWave
