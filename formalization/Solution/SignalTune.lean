module

public import Solution.ColumnMeters

/-! Quadratic spatial positions and affine velocities for the cosine and sine tests. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Measurement Select Lorentz.Repair
open Waves (Slot)
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Directions d m} {P : Model d} {l h N t : ℝ}


structure Tune (d : ℕ) where
  cov : Vec d →L[ℝ] ℝ
  τ : ℝ
  c : ℝ
  s : ℝ

namespace Tune
variable (U : Tune d) (l : ℝ) (x : Vec d)
def phase : V → ℝ := (U.cov : V → ℝ) - (fun _ ↦ U.cov x)
def base : V → ℝ := ((fun _ ↦ U.c*l^2) + (U.s*l) • U.phase x) -
  (U.c/2) • (U.phase x * U.phase x)
def rate : V → ℝ := (fun _ ↦ U.s*l*U.τ) - (U.c*U.τ) • U.phase x

theorem reg : Sm (U.phase x) := less U.cov.contDiff contDiff_const
theorem base_reg : Sm (U.base l x) :=
  less (plus contDiff_const (scale (U.reg x) _)) (scale (times (U.reg x) (U.reg x)) _)
theorem rate_reg : Sm (U.rate l x) := less contDiff_const (scale (U.reg x) _)
def test := Signal.of (U.base_reg l x) (U.rate_reg l x) (U.c*U.τ^2)
theorem vanish : U.phase x x = 0 := sub_self _
theorem grad (v : V) : δ v (U.phase x) = fun _ ↦ U.cov v := by
  rw [phase,δ_sub U.cov.contDiff contDiff_const,δ_const,sub_zero]
  funext y
  exact DFunLike.congr_fun U.cov.hasFDerivAt.fderiv v

theorem first (v : V) : δ v (U.base l x) =
    (fun _ ↦ U.s*l*U.cov v) - (U.c*U.cov v) • U.phase x := by
  rw [base,δ_sub (plus contDiff_const (scale (U.reg x) _)) (scale (times (U.reg x) (U.reg x)) _),
    δ_add contDiff_const (scale (U.reg x) _),δ_const,zero_add,δ_scale (U.reg x),
    δ_scale (times (U.reg x) (U.reg x)),δ_mul (U.reg x) (U.reg x),U.grad]
  ext1
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.add_apply]
  ring

theorem value : (U.test l x).f x = U.c*l^2 := by
  change U.base l x x = _
  simp [base,U.vanish]
theorem velocity : (U.test l x).g x = U.s*l*U.τ := by
  change U.rate l x x = _
  simp [rate,U.vanish]

theorem slope (v : V) : δ v (U.test l x).f x = U.s*l*U.cov v := by
  change δ v (U.base l x) x = _
  simp [U.first,U.vanish]

theorem mixed (v : V) : δ v (U.test l x).g x = -(U.c*U.τ*U.cov v) := by
  change δ v (U.rate l x) x = _
  rw [rate,δ_sub contDiff_const (scale (U.reg x) _),δ_const,δ_scale (U.reg x),U.grad]
  simp

theorem hess (v w : V) :
    δ v (δ w (U.test l x).f) x = -(U.c*U.cov w*U.cov v) := by
  change δ v (δ w (U.base l x)) x = _
  rw [U.first,δ_sub contDiff_const (scale (U.reg x) _),δ_const,δ_scale (U.reg x),U.grad]
  simp

theorem curved (L : Directions d m) (i j) :
    L.act i (L.act j (U.test l x).f) x = -(U.c*U.cov (L.D j x)*U.cov (L.D i x)) +
      U.s*l*U.cov (fderiv ℝ (L.D j) x (L.D i x)) := by
  rw [L.bend (U.test l x).hf,U.slope,U.hess]
end Tune

end Recovery

end RobustWave
