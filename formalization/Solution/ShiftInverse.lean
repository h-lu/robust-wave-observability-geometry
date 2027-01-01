module

public import Solution.Pencil
public import Mathlib.Topology.MetricSpace.Contracting

/-! Additive maps within half the identity error admit bounded additive inverses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}


theorem invert_shift {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : E → E) (ha : ∀ x y, f x - f y = f (x-y))
    (he : ∀ x, ‖f x - x‖ ≤ ‖x‖/2) :
    ∃ g : E → E, (∀ x, f (g x) = x) ∧ (∀ x, ‖g x‖ ≤ 2*‖x‖) ∧
      ∀ x y, g x - g y = g (x-y) := by
  have hn (x : E) : ‖x‖ ≤ 2*‖f x‖ := by
    have h := norm_le_norm_add_norm_sub' x (f x)
    rw [norm_sub_rev] at h
    linarith only [he x,h]
  have hi : Function.Injective f := by
    intro x y h
    have hu := hn (x-y)
    rw [←ha,h,sub_self,norm_zero,mul_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  have hs : Function.Surjective f := by
    intro x
    let φ := fun y ↦ x - (f y - y)
    have hh : ContractingWith (1/2) φ := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      rw [dist_eq_norm,dist_eq_norm,show φ a-φ b = -(f (a-b)-(a-b)) by unfold φ; rw [←ha]; abel,
        norm_neg]
      push_cast
      linarith only [he (a-b)]
    let y := ContractingWith.fixedPoint φ hh
    have hy : x - (f y-y) = y := hh.fixedPoint_isFixedPt
    exact ⟨y,by rw [sub_eq_iff_eq_add] at hy; rw [hy]; abel⟩
  choose g hg using hs
  refine ⟨g,hg,fun x ↦ ?_,fun x y ↦ hi ?_⟩
  · simpa only [hg] using hn (g x)
  rw [←ha,hg,hg,hg]

end Select

end RobustWave
