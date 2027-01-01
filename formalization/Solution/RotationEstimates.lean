module

public import Solution.Statement

/-! Explicit small-parameter bounds for the rotating obstruction in Section 13.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rotating

def cut (a : ℝ) := a + a^2
def bend (a : ℝ) := a + 3*a^2
def rate (a : ℝ) := a + 5*a^2

variable {a Y Z y z : ℝ}

theorem small_bounds (ha : a ∈ Ioo (0 : ℝ) (1/100)) :
    a < cut a ∧ cut a ≤ 2*a ∧ 0 < bend a ∧ bend a ≤ 2*a ∧
    0 < rate a ∧ rate a ≤ 2*a ∧ rate a - bend a = 2*a^2 := by
  unfold cut bend rate
  obtain ⟨ha,ha'⟩ := ha
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem contact_depth (ha : a ∈ Ioo (0 : ℝ) (1/100)) (hd : Z^2 + Y^2 ≤ 1)
    (he : Z - cut a - bend a * Y^2 = 0) : 0 < Z ∧ Z ≤ 4*a := by
  obtain ⟨hc,hc',hq,hq',_⟩ := small_bounds ha
  have h1 := mul_nonneg hq.le (sq_nonneg Y)
  have h2 := mul_le_of_le_one_right hq.le (show Y^2 ≤ 1 by linarith [sq_nonneg Z])
  constructor <;> linarith [ha.1]

theorem wall_contact (ha : a ∈ Ioo (0 : ℝ) (1/100)) (hd : Z^2 + Y^2 = 1)
    (he : Z - cut a - bend a * Y^2 = 0) : 0 < -Z + 2*bend a*Y^2 := by
  obtain ⟨hz,hz'⟩ := contact_depth ha hd.le he
  obtain ⟨_,_,hq,hq',_⟩ := small_bounds ha
  have hu := mul_le_mul hq' (pow_le_pow_left₀ hz.le hz' 2)
    (sq_nonneg Z) (by linarith : 0 ≤ 2*a)
  have hm := mul_pos (sq_pos_of_pos ha.1) (show 0 < 2 - 32*a by linarith [ha.2])
  have hdiff : bend a - cut a = 2*a^2 := by unfold bend cut; ring
  linarith [congrArg (fun t ↦ bend a * t) hd]

/-- Tangency uses the positive semicircle. A root already occurs where
the rotating normal component belongs to [-1/2,1/2]. -/
theorem tangent_exists (ha : a ∈ Ioo (0 : ℝ) (1/100)) (hd : Z^2 + Y^2 ≤ 1)
    (he : Z - cut a - bend a * Y^2 = 0) :
    ∃ z y : ℝ, z^2 + y^2 = 1 ∧ 1/2 ≤ y ∧ y ≤ 1 ∧
      (rate a * Y + z) - 2*bend a*Y*(y-rate a*Z) = 0 := by
  obtain ⟨hz,hz'⟩ := contact_depth ha hd he
  obtain ⟨_,_,hq,hq',hl,hl',_⟩ := small_bounds ha
  let g := fun z : ℝ ↦ Real.sqrt (1-z^2)
  let F := fun z : ℝ ↦ (rate a*Y+z)-2*bend a*Y*(g z-rate a*Z)
  have hg (z : ℝ) (h : z ∈ Icc (-(1/2):ℝ) (1/2)) :
      z^2 + (g z)^2 = 1 ∧ 1/2 ≤ g z ∧ g z ≤ 1 := by
    have hs : z^2 ≤ (1/2:ℝ)^2 := by nlinarith [h.1,h.2]
    have hs' : 0 ≤ 1-z^2 := by linarith
    dsimp [g]
    rw [Real.sq_sqrt hs', Real.le_sqrt (by norm_num) hs', Real.sqrt_le_one]
    exact ⟨by linarith,by linarith,by linarith [sq_nonneg z]⟩
  have hsmall (z : ℝ) (h : z ∈ Icc (-(1/2):ℝ) (1/2)) : |F z - z| < 1/2 := by
    have hy := (sq_le_one_iff_abs_le_one Y).mp (by linarith [sq_nonneg Z])
    obtain ⟨_,hg1,hg2⟩ := hg z h
    have hscale := mul_le_of_le_one_right hl.le (show Z ≤ 1 by linarith [ha.2])
    have hm : |g z-rate a*Z| ≤ 1 := abs_le.mpr
      ⟨by linarith [ha.2],by linarith [mul_pos hl hz]⟩
    dsimp [F]
    rw [sub_right_comm,add_sub_cancel_right]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hl,abs_of_pos (by positivity : 0 < 2*bend a)]
    linarith [mul_le_of_le_one_right hl.le hy,
      mul_le_of_le_one_right (by positivity : 0 ≤ 2*bend a) hy,
      mul_le_of_le_one_right (by positivity : 0 ≤ 2*bend a*|Y|) hm,ha.2]
  have hF : Continuous F := by unfold F g; fun_prop
  have hi : (0:ℝ) ∈ Icc (F (-(1/2))) (F (1/2)) :=
    ⟨by linarith [(abs_lt.mp (hsmall _ (left_mem_Icc.mpr (by norm_num)))).2],
     by linarith [(abs_lt.mp (hsmall _ (right_mem_Icc.mpr (by norm_num)))).1]⟩
  obtain ⟨z,hz,hf⟩ := intermediate_value_Icc (by norm_num : (-(1/2):ℝ) ≤ 1/2)
    hF.continuousOn hi
  exact ⟨z,g z,(hg z hz).1,(hg z hz).2.1,(hg z hz).2.2,hf⟩

/-- Positivity of the exact second variation. Tangency bounds the term
with Y by rate², so no estimate with an implicit remainder is needed. -/
theorem tangent_acceleration (ha : a ∈ Ioo (0 : ℝ) (1/100))
    (hd : Z^2 + Y^2 ≤ 1) (he : Z - cut a - bend a * Y^2 = 0)
    (hy : 1/2 ≤ y) (hy' : y ≤ 1)
    (ht : (rate a*Y+z)-2*bend a*Y*(y-rate a*Z) = 0) :
    0 < -(rate a)^2 * Z + 2*rate a*y -
      2*bend a*((y-rate a*Z)^2 + Y*(-(rate a)^2*Y - 2*rate a*z)) := by
  obtain ⟨hz,hz'⟩ := contact_depth ha hd he
  obtain ⟨_,_,hq,hq',hl,hl',hdiff⟩ := small_bounds ha
  have hscale := mul_le_of_le_one_right hl.le (show Z ≤ 1 by linarith [ha.2])
  have hv : 0 ≤ y-rate a*Z := by linarith [ha.2]
  have hv' : y-rate a*Z ≤ y := by linarith [mul_pos hl hz]
  have hv2 : (y-rate a*Z)^2 ≤ y :=
    by rw [sq]; exact (mul_le_of_le_one_right hv (hv'.trans hy')).trans hv'
  have hterm : Y*(-(rate a)^2*Y - 2*rate a*z) ≤ (rate a)^2 := by
    calc
      _ = (rate a)^2 * Y^2 - 4*rate a*bend a*Y^2*(y-rate a*Z) := by
        linear_combination -2 * rate a * Y * ht
      _ ≤ (rate a)^2 * Y^2 := sub_le_self _ (by positivity)
      _ ≤ (rate a)^2 := mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg Z])
  have hB := mul_le_mul_of_nonneg_left (add_le_add hv2 hterm)
    (show 0 ≤ 2*bend a by positivity)
  have hsmall := mul_le_mul (pow_le_pow_left₀ hl.le hl' 2)
    (show Z + 2*bend a ≤ 8*a by linarith) (by positivity) (sq_nonneg (2*a))
  have hpos := mul_pos (sq_pos_of_pos ha.1) (show 0 < 2-32*a by linarith [ha.2])
  have hacc := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*(rate a - bend a) by
    rw [hdiff]; positivity)
  linarith only [hacc,hB,hsmall,hpos,hdiff]

end Rotating

end RobustWave
