module

public import Solution.ActionHessian

/-! Endpoint blocks of the Hessian and the negative metric dual of the mixed block. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def firstBlock (A : Flight B p x) (a : Phase d) : TwoForm (Vec d) :=
  -(gForm B p a.1).comp ((A.firstD a).comp (linc d))
def lastBlock (A : Flight B p x) (a : Phase d) : TwoForm (Vec d) :=
  (gForm B p a.2).comp ((A.lastD a).comp (rinc d))
def move (A : Flight B p x) (a : Phase d) : Vec d →L[ℝ] Vec d :=
  -(A.lastD a).comp (linc d)

theorem first_apply (A : Flight B p x) (a : Phase d) (v w : Vec d) :
    A.firstBlock a v w = -gForm B p a.1 (A.firstD a (v,0)) w := rfl
theorem last_apply (A : Flight B p x) (a : Phase d) (v w : Vec d) :
    A.lastBlock a v w = gForm B p a.2 (A.lastD a (0,v)) w := rfl
theorem move_apply (A : Flight B p x) (a : Phase d) (v : Vec d) :
    A.move a v = -A.lastD a (v,0) := rfl

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem ValidPair.first_symm (h : A.ValidPair a) (v w : Vec d) :
    A.firstBlock a v w = A.firstBlock a w v := by
  simpa [first_apply,second] using h.symm hB (v,0) (w,0)
theorem ValidPair.last_symm (h : A.ValidPair a) (v w : Vec d) :
    A.lastBlock a v w = A.lastBlock a w v := by
  simpa [last_apply,second] using h.symm hB (0,v) (0,w)

theorem ValidPair.cross (h : A.ValidPair a) (v w : Vec d) :
    gForm B p a.2 (A.move a v) w = gForm B p a.1 (A.firstD a (0,w)) v := by
  have hh := h.symm hB (v,0) (0,w)
  simp only [second,map_zero,sub_zero,zero_sub] at hh
  rw [move_apply,map_neg,neg_apply,hh,neg_neg]

theorem ValidPair.first_row (h : A.ValidPair a) (v : Vec d) :
    A.firstBlock a (A.startV a) v = gForm B p a.1 (A.startV a) v := by
  rw [h.first_symm hB,first_apply,h.initial hB,h.close.df hB,map_zero,zero_sub,neg_neg]

theorem ValidPair.last_row (h : A.ValidPair a) (v : Vec d) :
    A.lastBlock a (A.endV a) v = gForm B p a.2 (A.endV a) v := by
  rw [h.last_symm hB,last_apply,h.final hB,h.close.df hB,map_zero,sub_zero]

theorem ValidPair.move_radial (h : A.ValidPair a) : A.move a (A.startV a) = A.endV a := by
  apply gForm_ext B h.close.sources.2
  intro v
  rw [h.cross hB,h.initial hB,h.close.df hB,map_zero,sub_zero]

theorem ValidPair.move_inner (h : A.ValidPair a) (v : Vec d) :
    gForm B p a.2 (A.endV a) (A.move a v) = gForm B p a.1 (A.startV a) v := by
  rw [gForm_symm,move_apply,map_neg,neg_apply,h.final hB,h.close.df hB,map_zero,zero_sub,neg_neg]

theorem ValidPair.split (h : A.ValidPair a) (v w : Vec d) :
    A.second a (v,w) (v,w) = A.firstBlock a v v + A.lastBlock a w w -
      2 * gForm B p a.2 (A.move a v) w := by
  unfold second
  simp only [show (v,w) = (v,(0:Vec d)) + ((0:Vec d),w) by simp,map_add,add_apply]
  rw [first_apply,last_apply,h.cross hB]
  have he := h.cross hB v w
  rw [move_apply,map_neg,neg_apply] at he
  linarith only [he]

end Flight

end Rays

end RobustWave
