module

public import Solution.HalfEquation

/-! Expansion of the divergence operator, with separate Sobolev estimates for the first derivatives and the known Hessian entries. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}


def term₁ (a : V → Matrix I I ℝ) (w : H1) (i j : I) (x : V) :=
  dd (fun y ↦ a y i j) i x * component w j x
def term₂ (a : V → Matrix I I ℝ) (D : I → H1) (i j : I) (x : V) :=
  a x i j * component (D j) i x

def divergence (a : V → Matrix I I ℝ) (w : H1) (D : I → H1) (x : V) :=
  ∑ i, ∑ j, (term₁ a w i j x + term₂ a D i j x)
def remainder (a : V → Matrix I I ℝ) (w : H1) (D : I → H1) (x : V) :=
  ∑ i, ∑ j, (term₁ a w i j x + if i = 0 ∧ j = 0 then 0 else term₂ a D i j x)

theorem split_normal (a : V → Matrix I I ℝ) (w : H1) (D : I → H1) (x : V) :
    divergence a w D x - remainder a w D x = term₂ a D 0 0 x := by
  unfold divergence remainder
  rw [←Finset.sum_sub_distrib]
  simp only [←Finset.sum_sub_distrib,add_sub_add_left_eq_sub]
  rw [Finset.sum_eq_single (0:I)]
  · rw [Finset.sum_eq_single (0:I)]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i hi hi'
    simp [hi']
  · simp

theorem term₁_order (hK : IsCompact K) (hw : Held (value₁ w) K)
    (hc : reg (fun x ↦ a x i j)) (hu : Order (k+1) (value₁ w)) :
    Order k (term₁ a w i j) :=
  (hu.coordinate j).mul hK (hw.coordinate hK j) (dd_smooth hc i)

theorem Rows.term₂_order (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (hc : reg (fun x ↦ a x i j)) (hu : Order k (component (D j) i)) :
    Order k (term₂ a D i j) :=
  hu.mul hK ((h.held hK hw j).coordinate hK i) hc

theorem Rows.div_order (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (hc : ∀ i j, reg (fun x ↦ a x i j)) (hu : Order (k+2) (value₁ w)) :
    Order k (divergence a w D) :=
  Order.sum fun i _ ↦ Order.sum fun j _ ↦
    (term₁_order (a:=a) hK hw (hc i j) (hu.weaken (Nat.le_succ _))).add
      (h.term₂_order (a:=a) hK hw (hc i j) ((h.lowers hu j).coordinate i))

theorem Rows.rest_order (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (ha : Medium a) (hu : Order (k+1) (value₁ w))
    (ht : ∀ j, j ≠ 0 → Order (k+1) (value₁ (D j))) : Order k (remainder a w D) := by
  apply Order.sum (u:=fun i x ↦ ∑ j, (term₁ a w i j x +
    if i = 0 ∧ j = 0 then 0 else term₂ a D i j x))
  intro i _
  apply Order.sum
  intro j _
  apply (term₁_order (a:=a) hK hw (ha.smooth i j) hu).add
  split_ifs with hc
  · exact Order.zero k
  exact h.term₂_order hK hw (ha.smooth i j) (h.mixed ht hc)

theorem Rows.held_div (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (a : V → Matrix I I ℝ) : Held (divergence a w D) K := by
  have h₁ := eventually_all.mpr fun i ↦ hw.coordinate hK i
  have h₂ := eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦
    (h.held hK hw j).coordinate hK i
  filter_upwards [h₁,h₂] with x hx hx' h
  simp [divergence,term₁,term₂,fun i ↦ hx i h,fun i j ↦ hx' i j h]

end WallSobolev

end RobustWave
