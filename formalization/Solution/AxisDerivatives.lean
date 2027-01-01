module

public import Solution.Axes

/-! Explicit first and second velocity data for both center and axis families. -/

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


theorem near_smooth (b K r e : ℝ) (hA : 0 < A) : (near b K r A e).Smooth := by
  have h₁ : ∀ t : ℝ, r*cosh (K*t)*(K*sinh (K*t)/cosh (K*t)) = r*(sinh (K*t)*K) := by
    intro t
    have h := Real.cosh_pos (K*t)
    field_simp
  have h₂ : (fun t : ℝ ↦ r*cosh (K*t)*(K*sinh (K*t)/cosh (K*t))) =
      fun t ↦ r*(sinh (K*t)*K) := funext h₁
  constructor
  · exact contDiff_const.mul (contDiff_const.mul contDiff_id).cosh
  · exact contDiff_const.add (contDiff_const.mul
      (((contDiff_const.mul contDiff_id).cosh.sub contDiff_const).add contDiff_const |>.div_const _))
  · exact contDiff_id.add (contDiff_const.mul ((contDiff_const.mul contDiff_id).sinh.neg.div_const _))
  · intro s
    dsimp only [near]
    rw [h₁]
    simpa using (((hasDerivAt_id' s).const_mul K).cosh.const_mul r)
  · intro s
    dsimp only [near]
    rw [h₂]
    convert ((((hasDerivAt_id' s).const_mul K).sinh.mul_const K).const_mul r) using 1
    ring
  · intro s
    convert (((((((hasDerivAt_id' s).const_mul A).cosh.sub_const (cosh (A*b))).add_const
      (sinh (A*b)/4)).div_const A).const_mul e).const_add (r*cosh (K*b))) using 1
    all_goals simp only [near,mul_one,zero_add]
    field_simp
  · intro s
    convert ((((hasDerivAt_id' s).const_mul A).sinh.const_mul e).const_add 0) using 1
    all_goals simp [near]
    ring
  · intro s
    convert (hasDerivAt_id' s).fun_add (((((hasDerivAt_id' s).const_mul A).sinh.neg).div_const A).const_mul e)
      using 1
    all_goals simp only [near,mul_one,Pi.neg_apply]
    field_simp
  · intro s
    convert (((((hasDerivAt_id' s).const_mul A).cosh.neg).const_mul e).const_add 1) using 1
    all_goals simp [near]
    ring

theorem far_smooth (b K r e : ℝ) (hA : 0 < A) : (far b K r A e).Smooth := by
  constructor
  · exact contDiff_const.mul (contDiff_const.mul contDiff_id).exp
  · exact (contDiff_id.add contDiff_const).add
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp.div_const _))
  · exact contDiff_const
  · intro s
    convert (((hasDerivAt_id' s).const_mul K).exp.const_mul r) using 1
    all_goals simp [far]
    ring
  · intro s
    convert ((((hasDerivAt_id' s).const_mul K).exp.const_mul r).mul_const K) using 1
    all_goals simp [far]
    ring
  · intro s
    convert ((hasDerivAt_id' s).add_const (2*b)).fun_add
      ((((hasDerivAt_id' s).const_mul (-A)).exp.div_const A).const_mul e) using 1
    all_goals simp [far]
    field_simp
  · intro s
    convert (((((hasDerivAt_id' s).const_mul (-A)).exp.neg).const_mul e).const_add 1) using 1
    all_goals simp [far]
    ring
  · exact fun s ↦ hasDerivAt_const s _
  · exact fun s ↦ hasDerivAt_const s _

end Axes

end Profile

end RobustWave
