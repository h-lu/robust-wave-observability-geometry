module

public import Solution.RotationEstimates
public import Solution.DiskNecessary

/-! Rotating orthonormal frame and exact derivatives of the defining inequality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rotating

/-- At t = 0 the normal points opposite to the radial observation segment. -/
def normal (e : Vec 2) (a t : ℝ) : Vec 2 :=
  Real.cos (rate a * t) • (-e) + Real.sin (rate a * t) • quarter (-e)
def tangent (e : Vec 2) (a t : ℝ) := quarter (normal e a t)

def Z (e : Vec 2) (a t : ℝ) (x : Vec 2) := ⟪normal e a t,x⟫
def Y (e : Vec 2) (a t : ℝ) (x : Vec 2) := ⟪tangent e a t,x⟫

def level (e : Vec 2) (a : ℝ) (p : ℝ × Vec 2) :=
  Z e a p.1 p.2 - cut a - bend a * (Y e a p.1 p.2)^2

variable {e x v : Vec 2} {a t : ℝ}

theorem normal_zero (e : Vec 2) (a : ℝ) : normal e a 0 = -e := by simp [normal]

theorem tangent_eq (e : Vec 2) (a t : ℝ) :
    tangent e a t = -Real.sin (rate a*t) • (-e) + Real.cos (rate a*t) • quarter (-e) := by
  ext i
  fin_cases i <;> simp [tangent,normal,quarter]
  ring

theorem normal_unit (he : ‖e‖ = 1) (a t : ℝ) : ‖normal e a t‖ = 1 := by
  have h : ‖normal e a t‖^2 = 1 := by
    unfold normal
    rw [orthonormal_norm_sq (by simpa using he) (by simpa using he)
      (inner_quarter (-e)), Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (normal e a t)]

theorem tangent_unit (he : ‖e‖ = 1) (a t : ℝ) : ‖tangent e a t‖ = 1 :=
  (norm_quarter _).trans (normal_unit he a t)

theorem frame_sq (he : ‖e‖ = 1) (a t : ℝ) (x : Vec 2) :
    Z e a t x ^ 2 + Y e a t x ^ 2 = ‖x‖ ^ 2 := plane_pythagoras (normal_unit he a t) x

theorem normal_deriv (e : Vec 2) (a t : ℝ) :
    HasDerivAt (normal e a) (rate a • tangent e a t) t := by
  have h := (hasDerivAt_id' t).const_mul (rate a)
  rw [tangent_eq,smul_add,smul_smul,smul_smul]
  unfold normal
  simpa [mul_comm _ (rate a),Function.comp_def] using
    (((h.cos).smul_const (-e)).fun_add (h.sin.smul_const (quarter (-e))))

theorem tangent_deriv (e : Vec 2) (a t : ℝ) :
    HasDerivAt (tangent e a) (-rate a • normal e a t) t := by
  have h := (hasDerivAt_id' t).const_mul (rate a)
  rw [show tangent e a = _ from funext (tangent_eq e a)]
  unfold normal
  rw [smul_add,smul_smul,smul_smul]
  simpa [mul_comm _ (rate a), Function.comp_def] using
    ((h.sin.fun_neg.smul_const (-e)).fun_add (h.cos.smul_const (quarter (-e))))

theorem level_continuous (e : Vec 2) (a : ℝ) : Continuous (level e a) := by
  have hn := (show Differentiable ℝ (normal e a) from
    fun t ↦ (normal_deriv e a t).differentiableAt).continuous
  have ht := (show Differentiable ℝ (tangent e a) from
    fun t ↦ (tangent_deriv e a t).differentiableAt).continuous
  unfold level Z Y
  fun_prop
theorem Z_deriv {p : ℝ → Vec 2} {s : ℝ} (e : Vec 2) (a t : ℝ)
    (h : HasDerivAt p v s) :
    HasDerivAt (fun r ↦ Z e a (t+r) (p r))
      (rate a * Y e a (t+s) (p s) + Z e a (t+s) v) s := by
  have hd := (normal_deriv e a (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
  simpa [Function.comp_def,Z,Y,real_inner_smul_left,add_comm] using hd.inner ℝ h

theorem Y_deriv {p : ℝ → Vec 2} {s : ℝ} (e : Vec 2) (a t : ℝ)
    (h : HasDerivAt p v s) :
    HasDerivAt (fun r ↦ Y e a (t+r) (p r))
      (Y e a (t+s) v - rate a * Z e a (t+s) (p s)) s := by
  have hd := (tangent_deriv e a (t+s)).scomp s ((hasDerivAt_id' s).const_add t)
  simpa [Function.comp_def,Z,Y,real_inner_smul_left,sub_eq_add_neg] using hd.inner ℝ h

theorem linear_path_deriv (x v : Vec 2) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const v).const_add x

def variation (e : Vec 2) (a t : ℝ) (x v : Vec 2) :=
  (rate a * Y e a t x + Z e a t v) - 2*bend a*Y e a t x*(Y e a t v-rate a*Z e a t x)

theorem light_deriv (e : Vec 2) (a t : ℝ) (x v : Vec 2) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ level e a (t+r,x+r • v))
      (variation e a (t+s) (x+s • v) v) s := by
  have hd := linear_path_deriv x v s
  have hh := ((Z_deriv e a t hd).sub_const (cut a)).fun_sub
    (((Y_deriv e a t hd).pow 2).const_mul (bend a))
  unfold variation
  convert hh using 1
  · rfl
  norm_num
  ring

theorem light_deriv_two (e : Vec 2) (a t : ℝ) (x v : Vec 2) :
    HasDerivAt (fun r : ℝ ↦ variation e a (t+r) (x+r • v) v)
      (-(rate a)^2 * Z e a t x + 2*rate a*Y e a t v -
       2*bend a*((Y e a t v-rate a*Z e a t x)^2 +
         Y e a t x*(-(rate a)^2*Y e a t x-2*rate a*Z e a t v))) 0 := by
  have hd := linear_path_deriv x v 0
  have h0 := hasDerivAt_const (0:ℝ) v
  have hy := Y_deriv e a t hd
  have hz := Z_deriv e a t hd
  have hh := ((hy.const_mul (rate a)).fun_add (Z_deriv e a t h0)).fun_sub
    ((hy.const_mul (2*bend a)).fun_mul
     ((Y_deriv e a t h0).fun_sub (hz.const_mul (rate a))))
  unfold variation
  convert hh using 1
  simp [show ∀ t, Z e a t 0 = 0 by simp [Z],show ∀ t, Y e a t 0 = 0 by simp [Y]]
  ring

theorem inward_deriv (e : Vec 2) (a t : ℝ) (x : Vec 2) :
    HasDerivAt (fun s : ℝ ↦ level e a (t,(1-s) • x))
      (-Z e a t x + 2*bend a*(Y e a t x)^2) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_sub 1
  have hh := ((h.mul_const (Z e a t x)).sub_const (cut a)).fun_sub
    (((h.mul_const (Y e a t x)).pow 2).const_mul (bend a))
  simp only [level,Z,Y,real_inner_smul_right]
  unfold Z Y at hh
  convert hh using 1
  norm_num
  ring

end Rotating

end RobustWave
