module

public import Solution.Offset

/-! The rotating linear functional plus a radial quadratic. Exact formulas on the wall and on straight unit light lines. -/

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
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}
variable {l c : ℝ}

def Frame.tangent (s χ : ℝ) (x : Vec 2) :=
  Real.cos χ * (s * P.Y x) - Real.sin χ * P.Z x
def Frame.normal (s χ : ℝ) (x : Vec 2) :=
  Real.sin χ * (s * P.Y x) + Real.cos χ * P.Z x

theorem Frame.normal_le (hs : s = 1 ∨ s = -1) (χ : ℝ) (x : Vec 2) :
    |P.normal s χ x| ≤ ‖x‖ := by
  have he : P.normal s χ x ^ 2 + P.tangent s χ x ^ 2 = ‖x‖ ^ 2 := by
    rw [← P.pyth]
    unfold normal tangent
    rcases hs with rfl|rfl <;>
      linear_combination (P.Y x ^ 2 + P.Z x ^ 2) * Real.sin_sq_add_cos_sq χ
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (P.tangent s χ x),norm_nonneg x])

def Frame.turnTest (d s l : ℝ) (z : ℝ × Vec 2) :=
  P.tangent s (P.chi d s l z.1) z.2 - P.offset d s l z.1 + thick a d l z

theorem Frame.test_eq (hs : s = 1 ∨ s = -1) (d l : ℝ) (z : ℝ × Vec 2) :
    P.turnTest d s l z =
      P.R d z * Real.sin (s * P.angle d z - P.chi d s l z.1) + thick a d l z := by
  rw [turnTest,Real.sin_sub,mul_sub,← mul_assoc,← mul_assoc,P.signed_sin hs,P.signed_cos hs]
  unfold tangent offset
  ring

theorem Frame.tangent_along (d s l : ℝ) (z v : ℝ × Vec 2) :
    let χ := P.chi d s l z.1
    Along (fun w ↦ P.tangent s (P.chi d s l w.1) w.2) z v
      (P.tangent s χ v.2 - spin a d l z.1 * v.1 * P.normal s χ z.2)
      (-accel a d l z.1*v.1^2*P.normal s χ z.2
        -2*spin a d l z.1*v.1*P.normal s χ v.2
        -(spin a d l z.1*v.1)^2*P.tangent s χ z.2) := by
  have hχ := P.chi_along d s l z v
  have hY := (Along.spatial P.Y z v).const_mul s
  have hZ := Along.spatial P.Z z v
  have he := (hχ.cos.mul hY).sub (hχ.sin.mul hZ)
  exact he.eq (by unfold tangent normal; ring) (by unfold tangent normal; ring)

theorem thick_along (a d l : ℝ) (z v : ℝ × Vec 2) :
    Along (thick a d l) z v
      (coeffD a d l μ z.1 * v.1 +
        (coeffD a d l (μ/2) z.1 * v.1 * ‖z.2‖^2 + q a d l z.1 * (2*⟪z.2,v.2⟫)))
      (coeffDD a d l μ z.1 * v.1^2 +
        (coeffDD a d l (μ/2) z.1 * v.1^2 * ‖z.2‖^2 +
          2 * (coeffD a d l (μ/2) z.1 * v.1) * (2*⟪z.2,v.2⟫) +
          q a d l z.1 * (2*‖v.2‖^2))) :=
  (coeff_along a d l μ z v).add ((coeff_along a d l (μ/2) z v).mul (Along.normSquare z v))

theorem Frame.wall_deriv (d s l : ℝ) (z : ℝ × Vec 2) (hw : ‖z.2‖ = 1)
    (he : P.turnTest d s l z = 0) :
    fderiv ℝ (P.turnTest d s l) z (0,z.2) = -A a d l z.1 + q a d l z.1 + P.offset d s l z.1 := by
  have h := (((P.tangent_along d s l z (0,z.2)).sub
    (P.offset_along d s l z (0,z.2))).add (thick_along a d l z (0,z.2))).first
  apply h.trans
  unfold turnTest thick at he
  rw [hw] at he
  simp only [mul_zero,sub_zero,zero_mul,zero_add,real_inner_self_eq_norm_sq,hw,one_pow]
  linarith

theorem Frame.light_deriv (d s l : ℝ) (z : ℝ × Vec 2) (hv : ‖v‖ = 1)
    (he : P.turnTest d s l z = 0) :
    let χ := P.chi d s l z.1
    fderiv ℝ (fun w ↦ fderiv ℝ (P.turnTest d s l) w (1,v)) z (1,v) =
      -accel a d l z.1 * P.normal s χ z.2 - 2 * spin a d l z.1 * P.normal s χ v
      + spin a d l z.1 ^ 2 * (thick a d l z - P.offset d s l z.1)
      - P.offsetDD d s l z.1 + coeffDD a d l μ z.1 + coeffDD a d l (μ/2) z.1 * ‖z.2‖ ^ 2
      + 4 * coeffD a d l (μ/2) z.1 * ⟪z.2,v⟫ + 2*q a d l z.1 := by
  have h := (((P.tangent_along d s l z (1,v)).sub
    (P.offset_along d s l z (1,v))).add (thick_along a d l z (1,v))).second
  apply h.trans
  unfold turnTest at he
  simp only [mul_one,one_pow,hv]
  linear_combination -spin a d l z.1 ^ 2 * he

theorem Frame.turn_regular (d s l : ℝ) (z : ℝ × Vec 2) :
    ContDiffAt ℝ 2 (P.turnTest d s l) z :=
  (((P.tangent_along d s l z 0).sub (P.offset_along d s l z 0)).add
    (thick_along a d l z 0)).reg


end DiskUpper

end RobustWave
