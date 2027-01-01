module

public import Solution.HalfOrders

/-! Realizing the weak coordinate derivatives, using their symmetry to leave just the pure normal second derivative. -/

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


def component (u : H1) (i : I) (x : V) := ⟪W1p.gradient u x,e i⟫

theorem component_deriv (u : H1) (i : I) : Weak (value₁ u) (component u i) (e i) :=
  (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn _

theorem Order.coordinate (hw : Order (k+1) (value₁ w)) (i : I) : Order k (component w i) :=
  hw.derive (component_deriv w i)

theorem Held.coordinate (hw : Held (value₁ w) K) (hK : IsCompact K) (i : I) :
    Held (component w i) K :=
  hw.diff hK (component_deriv w i)

def Rows (u : H1) (D : I → H1) :=
  ∀ i, Weak (value₁ u) (value₁ (D i)) (e i)

theorem rows (hu : Order 2 (value₁ u)) : ∃ D, Rows u D := by
  have h (i : I) : ∃ v : H1, Weak (value₁ u) (value₁ v) (e i) := by
    obtain ⟨U,hU⟩ := hu.coordinate i
    rw [Wkp.value_one] at hU
    exact ⟨U,(component_deriv u i).congr_ae_deriv hU.symm⟩
  exact Classical.axiomOfChoice h

variable {D : Fin (m+1) → W1p volume (upper m) 2}
namespace Rows

theorem eval (h : Rows u D) (j : I) :
    value₁ (D j) =ᵐ[μ₊] component u j := (h j).ae_eq (component_deriv u j)

theorem swap (h : Rows u D) (i j : I) :
    component (D j) i =ᵐ[μ₊] component (D i) j :=
  ((h j).comm (component_deriv (D j) i) (h i)).ae_eq (component_deriv (D i) j)

theorem held (h : Rows u D) (hK : IsCompact K) (hh : Held (value₁ u) K) (j : I) :
    Held (value₁ (D j)) K := hh.diff hK (h j)

theorem lowers (h : Rows u D) (hu : Order (k+1) (value₁ u)) (j : I) :
    Order k (value₁ (D j)) := hu.derive (h j)

theorem raises (h : Rows u D) (hd : ∀ i, Order k (value₁ (D i))) :
    Order (k+1) (value₁ u) :=
  Order.of_derivatives (Lp.memLp _) fun i ↦ ⟨_,h i,hd i⟩

theorem mixed (h : Rows u D) (ht : ∀ j, j ≠ 0 → Order (k+1) (value₁ (D j)))
    (hi : ¬ (i = 0 ∧ j = 0)) : Order k (component (D j) i) := by
  by_cases hj : j = 0
  · exact ((ht i (fun hi' ↦ hi ⟨hi',hj⟩)).coordinate j).congr (h.swap i j).symm
  exact (ht j hj).coordinate i

theorem complete (h : Rows u D) (ht : ∀ j, j ≠ 0 → Order (k+1) (value₁ (D j)))
    (hn : Order k (component (D 0) 0)) : Order (k+2) (value₁ u) := by
  apply h.raises
  intro j
  apply Order.of_derivatives (Lp.memLp _)
  intro i
  refine ⟨_,component_deriv _ i,?_⟩
  by_cases hc : i = 0 ∧ j = 0
  · exact hc.1.symm ▸ hc.2.symm ▸ hn
  exact h.mixed ht hc

end Rows

end WallSobolev

end RobustWave
