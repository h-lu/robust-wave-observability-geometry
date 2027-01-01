module

public import Solution.DiskContact
public import Solution.Hyperbolic

/-! Strict light Hessian and uniform exponential depth of the radial comparison function. -/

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

theorem weighted_second_neg {r W D E Y : ℝ}
    (hr : 0 < r) (hp : 0 < W) (he : 0 < E)
    (hd : |D| ≤ |α| * W) (hk : α^2 < k) :
    α^2 * W * (E * (1-r)) + 2 * D * (-k*E*Y) +
      W * (-k*E*(1+k*Y^2/r)) < 0 := by
  have hk' := lt_of_le_of_lt (sq_nonneg α) hk
  have h : -(D*Y) ≤ |α| * W * |Y| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*k*E by positivity)
  have hv := mul_pos hp (mul_pos he (sub_pos.mpr hk))
  have hs := mul_nonneg hp.le (mul_nonneg he.le (div_nonneg
    (sq_nonneg (k*|Y| - |α| * r)) hr.le))
  have hid : W * (E * ((k*|Y| - |α| * r)^2 / r)) =
      W * E * (k^2 * Y^2 / r - 2*k*|α| * |Y| + α^2*r) := by
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs]
    field_simp
  rw [hid] at hs
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hh,hv,hs]

def depthProfile (a α k : ℝ) (z : ℝ × Vec 2) :=
  weight a α z.1 * radial k (‖z.2‖^2)

theorem depth_regular (hk : k ∈ Ioo (0:ℝ) 1) (a α : ℝ) (z : ℝ × Vec 2) :
    ContDiffAt ℝ 2 (depthProfile a α k) z :=
  (weight_along a α z 0).reg.mul (radial_along hk z 0).reg

theorem depth_second (hk : k ∈ Ioo (0:ℝ) 1) (hg : α^2 < k)
    (a : ℝ) (z : ℝ × Vec 2) (hv : ‖v‖ = 1) :
    fderiv ℝ (fun x ↦ fderiv ℝ (depthProfile a α k) x (1,v)) z (1,v) < 0 := by
  have he := ((weight_along a α z (1,v)).mul (radial_along hk z (1,v))).second
  refine he.trans_lt ?_
  simp only [one_pow,mul_one,hv]
  exact weighted_second_neg (rho_pos hk (sq_nonneg _)) (weight_pos _ _ _) (Real.exp_pos _)
    (weightD_le _ _ _) hg

/-- Choosing α and k directly makes the constants absolute even when b varies. -/
theorem parameters (hb : 2 ≤ b) :
    let α := 1 - 1/b
    let k := 1 - 1/(2*b)
    0 < α ∧ k ∈ Ico (1/2:ℝ) 1 ∧ α^2 < k := by
  have h : 0 < b := by linarith
  dsimp only
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · exact sub_lt_self _ (by positivity)
  · field_simp; linarith

theorem depth_start (hb : 2 ≤ b) (h : t = -(b-1) ∨ t = b-1) (hx : ‖x‖ ≤ 1) :
    4 * (1-‖x‖^2) ≤ 16 * depthProfile (b-1) (1-1/b) (1-1/(2*b)) (t,x) := by
  rw [depthProfile,weight_ends _ _ _ h,one_mul]
  linarith [(radial_bounds (parameters hb).2.1 hx).1]

def depthFactor (b t : ℝ) := 32 * Real.exp 3 * Real.exp (-(b-|t|))

theorem depth_end (hb : 2 ≤ b) (hx : ‖x‖ ≤ 1) :
    16 * depthProfile (b-1) (1-1/b) (1-1/(2*b)) (t,x) ≤ depthFactor b t * (1-‖x‖) := by
  let α := 1-1/b
  have hα := (parameters hb).1
  have hw := (weight_exp hα.le (show 0 ≤ b-1 by linarith) t).2
  have h1 : -α * (b-1-|t|) ≤ 2 + (-(b-|t|)) := by
    have hp : 0 < b := by linarith
    unfold α
    field_simp
    linarith [abs_nonneg t]
  have hh := hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num))
  have hr := (radial_bounds (parameters hb).2.1 hx).2
  have hh' := mul_le_mul_of_nonneg_left hr (weight_pos (b-1) α t).le
  refine (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_right hh
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hx)))) (show (0:ℝ) ≤ 16 by norm_num)).trans_eq ?_
  rw [Real.exp_add,depthFactor,show (3:ℝ) = 2+1 by norm_num,Real.exp_add]
  ring

end DiskUpper

end RobustWave
