module

public import Solution.Radial

/-! Time profiles for disk depth, origin displacement, and rotating contacts. -/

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

variable {α k : ℝ}

def weight (b α t : ℝ) := Real.cosh (α*t) / Real.cosh (α*b)
def weightD (b α t : ℝ) := Real.sinh (α*t) * α / Real.cosh (α*b)

theorem weight_pos (b α t : ℝ) : 0 < weight b α t :=
  div_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem weight_ends (b α t : ℝ) (h : t = -b ∨ t = b) : weight b α t = 1 := by
  rcases h with rfl | rfl <;> simp [weight,(Real.cosh_pos _).ne']

theorem weight_le_one (h : |t| ≤ b) (α : ℝ) : weight b α t ≤ 1 := by
  apply (div_le_one (Real.cosh_pos _)).mpr
  rw [Real.cosh_le_cosh,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (le_abs_self _)) (abs_nonneg _)

theorem weightD_le (b α t : ℝ) :
    |weightD b α t| ≤ |α| * weight b α t := by
  have h : |Real.sinh (α*t)| ≤ Real.cosh (α*t) := by
    rw [Real.abs_sinh,← Real.cosh_abs (α*t)]
    exact (Real.sinh_lt_cosh _).le
  rw [weightD,weight,abs_div,abs_mul,abs_of_pos (Real.cosh_pos _),← mul_div_assoc,
    mul_comm |α|]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
    (Real.cosh_pos _).le

theorem weight_along (b α : ℝ) (z v : ℝ × Vec 2) :
    Along (fun a ↦ weight b α a.1) z v
      (weightD b α z.1 * v.1) (α^2 * weight b α z.1 * v.1^2) := by
  let c := (Real.cosh (α*b))⁻¹
  have h := (((Along.time z v).const_mul α).cosh).const_mul c
  have he : (fun a : ℝ × Vec 2 ↦ weight b α a.1) =
      (fun a ↦ c * Real.cosh (α*a.1)) := by ext; simp [weight,c,div_eq_mul_inv,mul_comm]
  rw [he]
  exact h.eq (by unfold c weightD; ring) (by unfold c weight; ring)

theorem cosh_bounds (x : ℝ) :
    Real.exp |x|/2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs x,Real.cosh_eq]
  constructor
  · linarith [Real.exp_pos (-|x|)]
  · linarith [Real.exp_le_exp.mpr (neg_le_self (abs_nonneg x))]

theorem weight_exp (hα : 0 ≤ α) (hb : 0 ≤ b) (t : ℝ) :
    Real.exp (-α*(b-|t|))/2 ≤ weight b α t ∧
      weight b α t ≤ 2*Real.exp (-α*(b-|t|)) := by
  obtain ⟨h1,h2⟩ := cosh_bounds (α*t)
  obtain ⟨h3,h4⟩ := cosh_bounds (α*b)
  rw [abs_mul,abs_of_nonneg hα] at h1 h2
  rw [abs_of_nonneg (mul_nonneg hα hb)] at h3 h4
  rw [show -α*(b-|t|) = α*|t| - α*b by ring,Real.exp_sub,weight]
  constructor
  · rw [div_right_comm]
    exact div_le_div₀ (Real.cosh_pos _).le h1 (Real.cosh_pos _) h4
  · have he := div_le_div₀ (Real.exp_pos _).le h2 (half_pos (Real.exp_pos _)) h3
    exact he.trans_eq (by ring)

end DiskUpper

end RobustWave
