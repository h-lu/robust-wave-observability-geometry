module

public import Solution.ShiftInverse

/-! Restricting jets to a spatial subspace. The coefficient of the time diagonal retains the ambient dimension. -/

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
namespace Screen
variable (E : Vec n →ₗᵢ[ℝ] Vec d)


def up : Flat n →L[ℝ] Flat d :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap E.toContinuousLinearMap

def down : Flat d →L[ℝ] Flat n :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.adjoint E.toContinuousLinearMap)

def rowIn : Row n →L[ℝ] Row d := (ContinuousLinearMap.id ℝ ℝ).prodMap (up E)
def rowOut : Row d →L[ℝ] Row n := (ContinuousLinearMap.id ℝ ℝ).prodMap (down E)

theorem up_norm (x : Flat n) : ‖up E x‖ = ‖x‖ := by
  change ‖(x.1,E x.2)‖ = _
  simp [Prod.norm_def]

theorem row_norm (x : Row n) : ‖rowIn E x‖ = ‖x‖ := by
  change ‖(x.1,up E x.2)‖ = _
  rw [Prod.norm_def]; dsimp only; rw [up_norm,Prod.norm_def (x:=x)]

theorem down_up (x : Flat n) : down E (up E x) = x := by
  refine Prod.ext rfl ?_
  exact DFunLike.congr_fun E.adjoint_comp_self x.2

theorem row_id (x : Row n) : rowOut E (rowIn E x) = x := Prod.ext rfl (down_up E x.2)

theorem down_pair (x : Flat d) (y : Flat n) :
    pairing (down E x) y = pairing x (up E y) :=
  congr_arg (x.1*y.1 + ·) (ContinuousLinearMap.adjoint_inner_left E.toContinuousLinearMap y.2 x.2)

def trim : Jet d →ₗ[ℝ] Jet n where
  toFun j := (rowOut E j.1,(down E).comp (j.2.comp (up E)))
  map_add' j k := by
    apply Prod.ext
    · exact map_add (rowOut E) _ _
    apply ContinuousLinearMap.ext
    intro u
    exact map_add (down E) _ _
  map_smul' c j := by
    apply Prod.ext
    · exact map_smul (rowOut E) _ _
    apply ContinuousLinearMap.ext
    intro u
    exact map_smul (down E) _ _

def middle (d : ℕ) (y x : Flat n) :=
  ((d:ℝ)*y.1*x.1 + ⟪y.2,x.2⟫,x.1 • y.2 + y.1 • x.2)

theorem turn_up (y x : Flat n) :
    turn (up E y) (up E x) = up E (middle d y x) := by
  change turn (y.1,E y.2) (x.1,E x.2) = ((middle d y x).1,E (middle d y x).2)
  simp [turn,middle,E.inner_map_map]

theorem effect {x : Row n} {y : Flat n} {j : Jet d}
    (hh : Motion 0 (rowIn E x) (up E y) j) :
    (trim E j).1 = x ∧ ∀ z, (trim E j).2 z = middle d y z := by
  refine ⟨(congr_arg (rowOut E) hh.1).trans (row_id E x),fun z ↦ ?_⟩
  change down E (j.2 (up E z)) = _
  rw [hh.2,turn_up,show valueBend 0 (rowIn E x).1 (up E z) = 0 by simp [valueBend],
    add_zero,down_up]

include E in
theorem lower (hd : 2 ≤ d) {j : Reading n} (hn : j.NearNull) (y : Flat n) :
    ‖y‖ * |j.p.1| ≤ 13*‖middle d y (flipT j.p)‖ := by
  have h₁ : 2*‖(up E (flipT j.p)).2‖^2 ≤ 3*(up E (flipT j.p)).1^2 := by
    change 2*‖E j.p.2‖^2 ≤ 3*(-j.p.1)^2
    rw [E.norm_map,neg_sq]
    rw [Reading.NearNull,Reading.Q,form_self] at hn
    linarith only [hn,le_abs_self (‖j.p.2‖^2-j.p.1^2)]
  have he := turn_lower hd h₁ (up E y)
  rw [turn_up,up_norm,up_norm] at he
  simpa only [show (up E (flipT j.p)).1 = -j.p.1 from rfl,abs_neg] using he

end Screen

end Select

end RobustWave
