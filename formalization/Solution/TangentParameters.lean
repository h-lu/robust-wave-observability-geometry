module

public import Solution.TimeCost

/-! Recover the radius and time displacement directly from the zero and tangency equations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}

namespace Axes
variable {P : Axes}


theorem Valid.recover (h : P.Valid C s) (ha : a ∈ J 1) (hr : 0 ≤ R)
    (hz : R^2 + P.Q s*x^2 = P.w s^2) (ht : P.Q s*x = R*a) :
    0 < R ∧ R = P.H s*P.E s/rad (P.E s) a ∧
    R^2 = P.H s^2*P.E s*ratio (P.E s) a ∧
    x = P.H s*ax (P.E s) a*(1-P.E s) := by
  have hn := rad_pos h.Epos ha
  have hf := (sub_pos.mpr h.Elt).ne'
  have hq : (1-P.E s)*P.Q s = P.E s := mul_div_cancel₀ _ hf
  have he : (R*rad (P.E s) a)^2 = (P.H s*P.E s)^2 := by
    rw [mul_pow,rad_sq h.Epos ha]
    have h₁ : P.Q s*R^2+R^2*a^2 = P.Q s*P.w s^2 := by
      linear_combination P.Q s * hz - congrArg (fun t : ℝ ↦ t^2) ht
    rw [h.width] at h₁
    linear_combination (1-P.E s)*h₁ - (R^2-P.H s^2*P.E s)*hq
  have hp := mul_pos h.Hpos h.Epos
  have he' := (sq_eq_sq₀ (mul_nonneg hr hn.le) hp.le).mp he
  have hr' : R = P.H s*P.E s/rad (P.E s) a := (eq_div_iff hn.ne').mpr he'
  refine ⟨hr'.trans_gt (div_pos hp hn),hr',?_,?_⟩
  · rw [hr',ratio]
    ring
  apply mul_left_cancel₀ h.qpos.ne'
  rw [ht,hr',Q,ax]
  field_simp

theorem Valid.rate_eq (h : P.Valid C s) (ha : a ∈ J 1) :
    P.rate s (P.H s*ax (P.E s) a*(1-P.E s)) =
      -(P.H s*P.E s/rad (P.E s) a)*angle (P.E s) a (P.B s) (P.c s) (P.g s) := by
  have hn := rad_pos h.Epos ha
  have hf := (sub_pos.mpr h.Elt).ne'
  have hh := h.Hpos
  rw [rate,q₁,Q,h.width,angle,ax,Axes.B]
  field_simp
  ring_nf
  rw [rad_sq h.Epos ha]
  ring

set_option maxHeartbeats 500000 in
theorem Valid.curve_eq (h : P.Valid C s) (q l : ℝ) :
    P.curve s (P.H s*q*(1-P.E s)) l =
      trimmed P.K (P.H s) (P.E s) q (P.B s) (P.c s) (P.g s) (P.D s) (P.G s) l := by
  have hf := (sub_pos.mpr h.Elt).ne'
  have hh := h.Hpos
  rw [curve,q₁,q₂,Q,h.width,trimmed,Axes.B]
  field_simp
  ring

end Axes

end Profile

end RobustWave
