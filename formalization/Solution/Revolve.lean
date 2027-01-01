module

public import Solution.PolarBox
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Distance to the rotation axis, Euclidean decomposition, smoothness and first derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

def radius (i : Fin d) (x : Vec d) := Real.sqrt (‖x‖^2 - (x i)^2)

def sweep (i : Fin d) (t : ℝ) (x : Vec d) : Cyl := (radius i x,x i,t)

def axial (i : Fin d) : Vec d →L[ℝ] ℝ := EuclideanSpace.proj i

theorem axis_dot (x : Vec d) (j : Fin d) : ⟪x,axis j⟫ = x j := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem axis_apply (i j : Fin d) : axis j i = if i = j then 1 else 0 := by
  simp [axis]

theorem vec_sq (x : Vec d) : ‖x‖^2 = ∑ j : Fin d, x j ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem axial_sq (i : Fin d) (x : Vec d) : (x i)^2 ≤ ‖x‖^2 := by
  rw [vec_sq]
  exact Finset.single_le_sum (f := fun j ↦ x j ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem radius_sq (i : Fin d) (x : Vec d) : radius i x ^ 2 = ‖x‖^2 - (x i)^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (axial_sq i x))

theorem radius_nonneg (i : Fin d) (x : Vec d) : 0 ≤ radius i x := Real.sqrt_nonneg _

theorem radius_cont (i : Fin d) : Continuous (radius i) :=
  ((continuous_norm.pow 2).sub ((axial i).continuous.pow 2)).sqrt

theorem radius_reg (h : 0 < radius i x) : ContDiffAt ℝ ∞ (radius i) x :=
  ((contDiffAt_id.norm_sq (𝕜 := ℝ)).sub ((axial i).contDiff.contDiffAt.pow 2)).sqrt
    (show ‖x‖^2 - (x i)^2 ≠ 0 by rw [← radius_sq]; positivity)

theorem sweep_reg (t : ℝ) (h : 0 < radius i x) : ContDiffAt ℝ ∞ (sweep i t) x :=
  (radius_reg h).prodMk ((axial i).contDiff.contDiffAt.prodMk contDiffAt_const)

theorem sweep_norm (i : Fin d) (t : ℝ) (x : Vec d) : ‖coord (sweep i t x)‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coord_sq]
  simp [sweep,radius_sq]

theorem radius_first (h : 0 < radius i x) (j : Fin d) :
    radius i x * δ (axis j) (radius i) x = x j - x i * axis j i := by
  have hd := (radius_reg h).differentiableAt (by simp)
  have he : (fun y ↦ radius i y ^ 2) = fun y ↦ ‖y‖^2 - (axial i y)^2 :=
    funext (radius_sq i)
  have hh := congrArg (fun u : Vec d → ℝ ↦ fderiv ℝ u x (axis j)) he
  erw [(hd.hasFDerivAt.pow 2).fderiv,
    ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.sub ((axial i).hasFDerivAt.pow 2)).fderiv] at hh
  norm_num [axis_dot,axial] at hh
  unfold δ
  linarith

theorem radius_second (h : 0 < radius i x) (j : Fin d) :
    radius i x * δ₂ (axis j) (axis j) (radius i) x =
      1 - (axis j i)^2 - (δ (axis j) (radius i) x)^2 := by
  have he : radius i * δ (axis j) (radius i) =ᶠ[𝓝 x]
      (axial j - (fun y ↦ axial i y * axis j i) : Vec d → ℝ) := by
    filter_upwards [((radius_cont i).tendsto x).eventually (lt_mem_nhds h)] with y hy
    exact radius_first hy j
  have hd := (radius_reg h).differentiableAt (by simp)
  have hd' := (δ_regAt (radius_reg h) (axis j)).differentiableAt (by simp)
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis j)
  rw [fderiv_mul hd hd',((axial j).hasFDerivAt.sub
    ((axial i).hasFDerivAt.mul_const (axis j i))).fderiv] at hh
  simp only [add_apply,smul_apply,smul_eq_mul,sub_apply] at hh
  have h₁ : axial j (axis j) = 1 := by change axis j j = 1; simp [axis_apply]
  rw [h₁] at hh
  unfold δ₂ δ
  unfold δ at hh
  change _ = 1 - axis j i * axis j i at hh
  linarith

theorem radius_axis (h : 0 < radius i x) : δ (axis i) (radius i) x = 0 := by
  apply (mul_eq_zero.mp (show radius i x * δ (axis i) (radius i) x = 0 from ?_)).resolve_left h.ne'
  rw [radius_first h,axis_apply,ite_eq_left rfl,mul_one,sub_self]

theorem radius_gradient (h : 0 < radius i x) :
    ∑ j : Fin d, (δ (axis j) (radius i) x)^2 = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.ne')
  rw [mul_one,Finset.mul_sum]
  have he (j : Fin d) : radius i x ^ 2 * δ (axis j) (radius i) x ^ 2 =
      (x j)^2 - if i = j then (x i)^2 else 0 := by
    rw [← mul_pow,radius_first h,axis_apply]
    by_cases hij : i = j
    · subst j
      simp
    simp [hij]
  simp only [he,Finset.sum_sub_distrib]
  simp [radius_sq,vec_sq]

theorem radius_lap (h : 0 < radius i x) :
    ∑ j : Fin d, δ₂ (axis j) (axis j) (radius i) x = (d-2 : ℝ) / radius i x := by
  apply (eq_div_iff h.ne').mpr
  rw [mul_comm,Finset.mul_sum]
  simp only [radius_second h,Finset.sum_sub_distrib,radius_gradient h]
  simp [axis_apply,ite_pow]
  ring

end Layers

end RobustWave
