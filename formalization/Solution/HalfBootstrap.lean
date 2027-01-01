module

public import Solution.HalfTangential
public import Solution.HalfRegularity

/-! Dirichlet regularity of all finite orders at a flat wall, with no analyticity assumption on the coefficients. -/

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


theorem Equation.base {w : H₀₁} (he : Equation a w.val f) (ha : Medium a)
    (hf : MemLp f 2 μ₊) : Order 2 (value₁ w.val) := by
  obtain ⟨l,L,c,hell,hlip⟩ := ha.elliptic
  let F := hf.toLp f
  have h (φ : 𝓓(H,ℝ)) : |energyFormH1 a 0 0 w.val (W1p.ofTestFunctionₗ volume H 2 φ)| ≤
      ‖F‖ * ‖testFunctionLp (mu:=volume) 2 φ‖ := by
    rw [he φ]
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_real_inner_le_norm F
      (testFunctionLp (mu:=volume) 2 φ))
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [testFunctionLp_apply_ae (mu:=volume) 2 φ,hf.coeFn_toLp] with x hv ht
    simp [F,hv,ht,mul_comm]
  obtain ⟨W,hW⟩ := half_regular_of_bound (axis_ne_zero (0 : I)) mem_upper hell hlip w ‖F‖ h
  refine ⟨W,?_⟩
  erw [Wkp.value_succ 1,Wkp.value_one,hW]

theorem Order.diff (hf : Order (k+1) f) (v : V) : ∃ g, Weak f g v ∧ Order k g := by
  obtain ⟨U,hU⟩ := hf
  exact ⟨_,(Wkp.hasWeakLineDerivOn_lineDerivL v k U).congr_ae hU,
    ⟨_,EventuallyEq.rfl⟩⟩

theorem Rows.differentiate (h : Rows w D) (hK : IsCompact K) (hw : Held (value₁ w) K)
    (ha : Medium a) (hu : Order (k+2) (value₁ w)) (he : Equation a w f)
    (hf : Order (k+1) f) (j : I) :
    ∃ g, Order k g ∧ Equation a (D j) g := by
  let b := fun x : V ↦ Matrix.of (fun i t : I ↦ dd (fun y ↦ a y i t) j x)
  have hb (i t : I) : reg (fun x ↦ b x i t) := dd_smooth (ha.smooth i t) j
  obtain ⟨g,hg,hg'⟩ := hf.diff (e j)
  exact ⟨_,hg'.add (h.div_order (a:=b) hK hw hb hu),
    energyFormH1_ofTestFunctionₗ_eq_setIntegral_of_hasWeakLineDerivOn
      (fun i t ↦ (ha.smooth i t).contDiffOn) he (h j) h hg⟩

theorem bootstrap {w : H₀₁} (ha : Medium a) (hK : IsCompact K)
    (hw : Held (value₁ w.val) K) (hf : Order k f) (he : Equation a w.val f) :
    Order (k+2) (value₁ w.val) := by
  induction k generalizing w f with
  | zero => exact he.base ha hf.mem
  | succ k ih =>
    have hu := ih hw (hf.weaken (Nat.le_succ _)) he
    have hu₂ : Order 2 (value₁ w.val) := hu.weaken (by omega)
    obtain ⟨D,h⟩ := rows hu₂
    refine h.recover hK hw ha hu he hf ?_
    intro j hj
    have hz := h.tangent hK hw hu₂ hj
    obtain ⟨g,hg,he'⟩ := h.differentiate hK hw ha hu he hf j
    exact ih (w:=⟨D j,hz⟩) (h.held hK hw j) hg he'

end WallSobolev

end RobustWave
