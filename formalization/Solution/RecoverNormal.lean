module

public import Solution.HalfDivergence

/-! Recovery of the pure normal second derivative in arbitrary Sobolev order from the equation and the tangential estimates. -/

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


theorem Rows.equation (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (ha : Medium a) (hu : Order 2 (value₁ w))
    (he : Equation a w f) (hf : MemLp f 2 μ₊) :
    ∀ᵐ x ∂μ₊, f x + divergence a w D x = 0 := by
  apply fundamental hf (h.div_order (k:=0) hK hw ha.smooth hu).mem
  intro φ
  rw [←he φ]
  exact energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_of_hasWeakLineDerivOn
    (fun i j ↦ (ha.smooth i j).contDiffOn) h φ

theorem Rows.recover (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (ha : Medium a) (hu : Order (k+2) (value₁ w))
    (he : Equation a w f) (hf : Order (k+1) f)
    (ht : ∀ j, j ≠ 0 → Order (k+2) (value₁ (D j))) :
    Order (k+3) (value₁ w) := by
  have hv := h.equation hK hw ha (hu.weaken (by omega)) he hf.mem
  have hm := (hf.add (h.rest_order hK hw ha hu ht)).neg
  let b := fun x ↦ a x 0 0
  have hh : Order (k+1) (fun x ↦ b x * component (D 0) 0 x) := by
    apply hm.congr
    filter_upwards [hv] with x hx
    exact (show -(f x + remainder a w D x) = term₂ a D 0 0 x by
      linarith only [hx,split_normal a w D x])
  have hc : Held (fun x ↦ b x * component (D 0) 0 x) K := by
    filter_upwards [(h.held hK hw 0).coordinate hK 0] with x hx hx'
    rw [hx hx',mul_zero]
  apply h.complete ht
  apply (hh.mul hK hc ((ha.smooth 0 0).inv fun x ↦ (ha.positive x _).ne')).congr
  exact Eventually.of_forall fun x ↦ inv_mul_cancel_left₀ (ha.positive x 0).ne' _

end WallSobolev

end RobustWave
