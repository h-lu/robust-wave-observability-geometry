module

public import Solution.StarDirections

/-! Spatial branches around each ray. A smooth transition suppresses the backward part. On the forward part the slope decreases to one from above. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

def fall (c s : ℝ) := s + (1-exp (-12*c*s))/(12*c)
def extra (c s : ℝ) := c*s^2 - fall c s
def raw (a c : ℝ) (v x : Vec d) := 2*a - c*‖x‖^2 + extra c ⟪v,x⟫
def height (a c : ℝ) (v x : Vec d) :=
  2*a - c*‖x‖^2 + smoothTransition (c*⟪v,x⟫) * extra c ⟪v,x⟫

theorem fall_bounds (hc : 0 < c) (hs : 0 ≤ s) :
    s ≤ fall c s ∧ fall c s ≤ 2*s := by
  have hh : exp (-12*c*s) ≤ 1 := exp_le_one_iff.mpr <| by nlinarith [mul_nonneg hc.le hs]
  have ht : 0 < 12*c := by positivity
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hh) ht.le),?_⟩
  have hu : (1-exp (-12*c*s))/(12*c) ≤ s := (div_le_iff₀ ht).mpr
    (by linarith [add_one_le_exp (-12*c*s)])
  unfold fall
  linarith

theorem emerge (hs : 1 ≤ c * ⟪v,x⟫) :
    height a c v x = raw a c v x := by
  rw [height,smoothTransition.one_of_one_le hs,one_mul,raw]

theorem near_raw (hs : 1 < c * ⟪v,x⟫) (a : ℝ) : height a c v =ᶠ[𝓝 x] raw a c v := by
  have hh : ContinuousAt (fun y ↦ c * ⟪v,y⟫) x := by fun_prop
  filter_upwards [hh.eventually (lt_mem_nhds hs)] with y hy
  rw [height,smoothTransition.one_of_one_le (le_of_lt hy),one_mul,raw]

theorem backwards (hc : 0 < c) (hs : c * ⟪v,x⟫ ≤ 1) :
    height a c v x ≤ 2*a - c*‖x‖^2 := by
  apply add_le_of_nonpos_right
  rcases le_total ⟪v,x⟫ 0 with h|h
  · rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le h),zero_mul]
  · apply mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
    have he := (fall_bounds hc h).1
    unfold extra
    nlinarith [mul_le_mul_of_nonneg_right hs h]

theorem forward (hc : 0 < c) (hs : 0 ≤ ⟪v,x⟫) :
    2*a - c*‖x‖^2 - 2*⟪v,x⟫ ≤ height a c v x := by
  have h₀ := smoothTransition.nonneg (c*⟪v,x⟫)
  have h₁ := smoothTransition.le_one (c*⟪v,x⟫)
  have hh : -(2*⟪v,x⟫) ≤ extra c ⟪v,x⟫ := by
    unfold extra
    linarith [(fall_bounds hc hs).2,mul_nonneg hc.le (sq_nonneg ⟪v,x⟫)]
  unfold height
  linarith [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_right h₁ hs]

theorem strict_gain (hc : 0 < c) (hs : 3 < c * ⟪v,x⟫) :
    2*a - c*‖x‖^2 < height a c v x := by
  have h : 0 < ⟪v,x⟫ := pos_of_mul_pos_right (by linarith : 0 < c * ⟪v,x⟫) hc.le
  rw [emerge (by linarith),raw,extra]
  apply lt_add_of_pos_right
  nlinarith [(fall_bounds hc h.le).2, mul_lt_mul_of_pos_right hs h]

theorem value_middle (a c : ℝ) (v : Vec d) : height a c v 0 = 2*a := by
  simp [height, smoothTransition.zero_of_nonpos]

theorem height_smooth (a c : ℝ) (v : Vec d) : ContDiff ℝ ∞ (height a c v) := by
  have hi : ContDiff ℝ ∞ (fun x ↦ ⟪v,x⟫) := (innerSL ℝ v).contDiff
  have h₀ : ContDiff ℝ ∞ (fun x ↦ smoothTransition (c*⟪v,x⟫)) :=
    smoothTransition.contDiff.comp (contDiff_const.mul hi)
  unfold height extra fall
  have hr : ContDiff ℝ ∞ (fun x : Vec d ↦ ‖x‖^2) := contDiff_id.norm_sq ℝ
  fun_prop

theorem distance_sq (hv : ‖v‖ = 1) (x : Vec d) :
    ‖x - ⟪v,x⟫ • v‖^2 = ‖x‖^2 - ⟪v,x⟫^2 := by
  rw [norm_sub_sq_real,norm_smul,hv,mul_one,real_inner_smul_right,
    real_inner_comm x v,Real.norm_eq_abs,sq_abs]
  ring

theorem upper (hv : ‖v‖ = 1) (hc : 0 < c) (hs : 1 ≤ c * ⟪v,x⟫) :
    height a c v x ≤ 2*a - ⟪v,x⟫ - c*‖x - ⟪v,x⟫ • v‖^2 := by
  have h := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hs) hc.le
  rw [emerge hs,raw,extra,distance_sq hv]
  linarith [(fall_bounds hc h.le).1]

end StarFront

end RobustWave
