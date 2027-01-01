module

public import Solution.KernelLower

/-! Time derivatives of smooth complex profiles along the auxiliary one-dimensional wave. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
abbrev Plane := ℝ × Vec 1
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}


def tick (k : ℕ) := (Aperture.D θ)^[k]

theorem tick_reg (hf : Sm f) (k : ℕ) : Sm (tick k f) := by
  induction k with
  | zero => exact hf
  | succ k h =>
    rw [tick, Function.iterate_succ_apply']
    exact D_reg h _

theorem tick_next (k : ℕ) (f : E → ℂ) : tick (k+1) f = tick k (D θ f) := rfl

theorem tick_add (hf : Sm f) (hg : Sm g) (k : ℕ) :
    tick k (f+g) = tick k f + tick k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [tick_next,D_add hf hg,ih (D_reg hf _) (D_reg hg _)]
    rfl

theorem tick_scale (hf : Sm f) (c : ℂ) (k : ℕ) :
    tick k (fun z ↦ c * f z) = fun z ↦ c * tick k f z := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [tick_next,D_scale hf,ih (D_reg hf _)]
    rfl

def pt (t s : ℝ) : E := (t,s • axis 0)

theorem norm_pt (s : ℝ) : ‖(pt t s).2-(0:Vec 1)‖ = |s| := by simp [pt,norm_smul,axis]

theorem pt_reg : Sm (Function.uncurry pt) :=
  contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)

def read (v : Bool) : ℂ →L[ℝ] ℝ := if v then -Complex.imCLM else Complex.reCLM

@[simp] theorem read_false (a : ℂ) : read false a = a.re := rfl
@[simp] theorem read_true (a : ℂ) : read true a = -a.im := rfl

theorem read_bound (v : Bool) (a : ℂ) : |read v a| ≤ ‖a‖ := by
  cases v
  · exact Complex.abs_re_le_norm _
  · rw [read_true, abs_neg]
    exact Complex.abs_im_le_norm _

theorem read_smooth (v : Bool) (hf : Sm f) : Sm (fun x : ℝ × ℝ ↦ read v (f (pt x.1 x.2))) :=
  (read v).contDiff.comp (hf.comp pt_reg)

theorem time_D (v : Bool) (hf : Sm f) (t s : ℝ) :
    HasDerivAt (fun r ↦ read v (f (pt r s))) (read v (D θ f (pt t s))) t :=
  (read v).hasFDerivAt.comp_hasDerivAt t (((hf.differentiable (by simp) (pt t s)).hasFDerivAt).comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (s • axis (0 : Fin 1)))))

theorem space_D (v : Bool) (hf : Sm f) (t s : ℝ) :
    HasDerivAt (fun r ↦ read v (f (pt t r))) (read v (D ξ f (pt t s))) s := by
  have hh : HasDerivAt (pt t) ξ s := by
    simpa only [one_smul] using! (hasDerivAt_const s t).prodMk
      ((hasDerivAt_id' s).smul_const (axis (0 : Fin 1)))
  exact (read v).hasFDerivAt.comp_hasDerivAt s
    (((hf.differentiable (by simp) (pt t s)).hasFDerivAt).comp_hasDerivAt s hh)

end Transmute

end RobustWave
