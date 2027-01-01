module

public import Solution.Frame

/-! Apply the hull estimate in stretched coordinates. Convert to inequalities for the support functional on the central ball, bottom point and point of maximal width. -/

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

namespace Frame

def stretchLinear : Vec 2 ≃ₗ[ℝ] ℂ where
  toFun x := ⟨P.Y x / P.h,P.Z x⟩
  invFun z := (P.h * z.re) • P.e + z.im • P.j
  left_inv x := by
    dsimp
    rw [mul_div_cancel₀ _ P.hpos.ne',P.expand]
  right_inv z := by
    apply Complex.ext
    · simp [P.hpos.ne']
    · simp
  map_add' x y := by
    apply Complex.ext <;> simp [add_div]
  map_smul' r x := by
    apply Complex.ext <;> simp [Complex.real_smul,mul_div_assoc]

def stretch := P.stretchLinear.toContinuousLinearEquiv

theorem stretch_re (x : Vec 2) : (P.stretch x).re = P.Y x / P.h := rfl
theorem stretch_im (x : Vec 2) : (P.stretch x).im = P.Z x := rfl

theorem stretch_norm (hx : x ∈ W) : ‖P.stretch x‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [P.stretch_re,P.stretch_im,abs_div,abs_of_pos P.hpos]
  have h₁ : |P.Y x| / P.h ≤ 1 := (div_le_one P.hpos).mpr (P.width x hx)
  have h₂ := (P.Zle x).trans (P.Xle (subset_closure hx))
  linarith

theorem stretch_diam (x) (hx : x ∈ W) (y) (hy : y ∈ W) : ‖P.stretch (x-y)‖ ≤ 4 := by
  rw [map_sub]
  linarith [norm_sub_le (P.stretch x) (P.stretch y),P.stretch_norm hx,P.stretch_norm hy]

theorem support_normal (t : ℝ) :
    ∃ n, (∀ x, proj P.stretch t x = ⟪n,x⟫) ∧ 1 ≤ P.h * |P.Y n| + |P.Z n| := by
  let n := (InnerProductSpace.toDual ℝ (Vec 2)).symm (proj P.stretch t)
  have he (x : Vec 2) : proj P.stretch t x = ⟪n,x⟫ := by
    rw [← InnerProductSpace.toDual_apply_apply]
    simp [n]
  refine ⟨n,he,?_⟩
  have h₁ : (turn (-t)).re = P.h * P.Y n := by
    have eq := he P.e
    rw [proj_apply,Complex.mul_re,P.stretch_re,P.stretch_im,P.Ye,P.Ze,mul_zero,
      sub_zero,← mul_div_assoc,mul_one,div_eq_iff P.hpos.ne',real_inner_comm] at eq
    rw [eq,mul_comm]
    rfl
  have h₂ : -(turn (-t)).im = P.Z n := by
    have eq := he P.j
    rw [proj_apply,Complex.mul_re,P.stretch_re,P.stretch_im,P.Yj,P.Zj,zero_div,mul_zero,
      mul_one,zero_sub,real_inner_comm] at eq
    exact eq
  have h := Complex.norm_le_abs_re_add_abs_im (turn (-t))
  rwa [norm_turn,h₁,← abs_neg (turn (-t)).im,h₂,abs_mul,abs_of_pos P.hpos] at h

theorem inner_coords (n x : Vec 2) : ⟪n,x⟫ = P.Y n * P.Y x + P.Z n * P.Z x := by
  calc
    _ = ⟪P.Y n • P.e + P.Z n • P.j,x⟫ := by rw [P.expand]
    _ = _ := by rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]; rfl

end Frame

structure Separator (P : Frame W a) (x : Vec 2) (E : ℝ) where
  n : Vec 2
  width : 1 ≤ P.h * |P.Y n| + |P.Z n|
  level : ℝ
  eq : level = ⟪n,x⟫ + E
  ball : a * ‖n‖ ≤ level
  edge : -P.Z n ≤ level
  peak : P.h * P.Y n ≤ level + |P.Z n|

theorem Frame.separator (D : Contact W b F) (hz : z ∈ F) (ht : |z.1| ≤ b-2) :
    Nonempty (Separator P z.2 (loss 4 b z)) := by
  obtain ⟨t,hs⟩ := D.hull P.win.1 P.win.2.1.2 (by norm_num : (0:ℝ) < 4) P.stretch_diam hz ht
  obtain ⟨n,he,hn⟩ := P.support_normal t
  let K := ⟪n,z.2⟫ + loss 4 b z
  have hl (x) (hx : x ∈ closure (convexHull ℝ W)) : ⟪n,x⟫ ≤ K := by
    have h := hs x hx
    rw [he,inner_sub_right] at h
    unfold K
    linarith
  refine ⟨⟨n,hn,K,rfl,?_,?_,?_⟩⟩
  · have hn' : n ≠ 0 := by rintro rfl; norm_num at hn
    have h := norm_pos_iff.mpr hn'
    have hx : (a / ‖n‖) • n ∈ closedBall (0:Vec 2) a := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
        (div_nonneg P.apos.le h.le),div_mul_cancel₀ _ h.ne']
    have hh := hl _ (P.ball hx)
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
      show a/‖n‖*‖n‖^2 = a * ‖n‖ by field_simp] at hh
    exact hh
  · have h := hl (-P.j) (subset_closure (subset_convexHull ℝ _ P.bottom))
    rw [inner_neg_right,real_inner_comm] at h
    exact h
  · obtain ⟨y,hy,h⟩ := P.peak
    have h₁ := hl y (closure_mono (subset_convexHull ℝ _) hy)
    rw [P.inner_coords,show P.Y y = P.h from h] at h₁
    have h₂ := mul_le_mul_of_nonneg_left ((P.Zle y).trans (P.Xle hy)) (abs_nonneg (P.Z n))
    rw [← abs_mul,mul_one] at h₂
    linarith [(abs_le.mp h₂).1]


end DiskUpper

end RobustWave
