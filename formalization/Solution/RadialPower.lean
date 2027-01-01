module

public import Solution.AnnulusSequence
public import Solution.PullHess
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Radial conjugation by a real power. It removes the first derivative from polar coordinates and from the rotational lift in arbitrary dimension. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


variable {α : ℝ}

def logarithm (α : ℝ) (x : Cyl) := -α * Real.log x.1
def power (α t : ℝ) := Real.exp (-α * Real.log t)
def weighted (α : ℝ) (u : Cyl → ℝ) := twist (logarithm α) u
def plain (m : ℝ) (u : Cyl → ℝ) (x : Cyl) :=
  δ₂ er er u x + m * δ₂ ea ea u x - δ₂ et et u x

theorem power_pos (α t : ℝ) : 0 < power α t := Real.exp_pos _

theorem log_reg (α : ℝ) (hx : 0 < x.1) : ContDiffAt ℝ ∞ (logarithm α) x :=
  contDiffAt_const.mul (contDiffAt_fst.log hx.ne')

theorem weighted_reg (α : ℝ) (hx : 0 < x.1) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (weighted α u) x := (log_reg α hx).exp.mul hu

theorem log_first (α : ℝ) (hx : 0 < x.1) (v : Cyl) :
    δ v (logarithm α) x = -α*x.1⁻¹*v.1 := by
  have h := (((Real.hasDerivAt_log hx.ne').const_mul (-α)).comp_hasFDerivAt
    (f := Prod.fst) x ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt))
  exact DFunLike.congr_fun h.fderiv v

theorem log_second (α : ℝ) (hx : 0 < x.1) (v : Cyl) :
    δ₂ v v (logarithm α) x = α / x.1^2 * v.1^2 := by
  let a (t : ℝ) := -α * t⁻¹ * v.1
  have he : δ v (logarithm α) =ᶠ[𝓝 x] a ∘ Prod.fst := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact log_first α hy v
  have h := (((hasDerivAt_inv hx.ne').const_mul (-α)).mul_const v.1).comp_hasFDerivAt
    (f := Prod.fst) x ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
  change fderiv ℝ (δ v (logarithm α)) x v = _
  rw [he.fderiv_eq]
  unfold a
  rw [h.fderiv,smul_apply,smul_eq_mul]
  simp [div_eq_mul_inv]
  ring

theorem weighted_side (α : ℝ) (hx : 0 < x.1) (hu : ContDiffAt ℝ ∞ u x)
    (v : Cyl) (hv : v.1 = 0) :
    δ₂ v v (weighted α u) x = power α x.1 * δ₂ v v u x := by
  rw [weighted,δ₂_twist (log_reg α hx) hu,log_second α hx,log_first α hx,hv]
  simp [logarithm,power]

theorem conjugate (α m : ℝ) (hx : 0 < x.1) (hu : ContDiffAt ℝ ∞ u x) :
    plain m (weighted α u) x + 2*α/x.1 * δ er (weighted α u) x =
      power α x.1 * (plain m u x + α*(1-α)/x.1^2 * u x) := by
  rw [plain,weighted_side α hx hu ea rfl,weighted_side α hx hu et rfl,weighted,
    δ₂_twist (log_reg α hx) hu,δ_twist ((log_reg α hx).differentiableAt (by simp))
    (hu.differentiableAt (by simp)),log_second α hx,log_first α hx]
  simp only [plain,power,logarithm,show er.1 = 1 from rfl,div_eq_mul_inv,← inv_pow]
  ring

theorem weighted_apply (α : ℝ) (u : Cyl → ℝ) (x : Cyl) :
    weighted α u x = power α x.1*u x := rfl

end Layers

end RobustWave
