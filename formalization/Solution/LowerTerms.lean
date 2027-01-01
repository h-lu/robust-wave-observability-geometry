module

public import Solution.HalfBootstrap

/-! Compactly supported first-order errors act continuously against tests on H¹. Their strong Sobolev order loses at most one derivative. -/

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


def Lower (T : H1 → V → ℝ) :=
  (∀ k w, Order (k+1) (value₁ w) → Order k (T w)) ∧
    ∀ φ : 𝓓(H,ℝ), Continuous (fun w ↦ ∫ x in (H : Set V), T w x * φ x)

namespace Lower
variable {T S : W1p volume (upper m) 2 → Vec (m+1) → ℝ}

theorem int (hT : Lower T) (w : H1) (φ : 𝓓(H,ℝ)) :
    Integrable (fun x ↦ T w x * φ x) μ₊ :=
  (hT.1 0 w (Order.one w)).mem.integrable_mul (memLp_testFunction (mu:=volume) 2 φ)

theorem add (hT : Lower T) (hS : Lower S) : Lower (fun w x ↦ T w x + S w x) := by
  refine ⟨fun k w hw ↦ (hT.1 k w hw).add (hS.1 k w hw),fun φ ↦ ?_⟩
  simp_rw [add_mul,integral_add (hT.int _ φ) (hS.int _ φ)]
  exact (hT.2 φ).add (hS.2 φ)

theorem sum {α : Type*} {s : Finset α} {T : α → H1 → V → ℝ}
    (ht : ∀ i ∈ s, Lower (T i)) : Lower (fun w x ↦ ∑ i ∈ s, T i w x) := by
  refine ⟨fun k w hw ↦ Order.sum fun i hi ↦ (ht i hi).1 k w hw,fun φ ↦ ?_⟩
  simp_rw [Finset.sum_mul,integral_finsetSum s (fun i hi ↦ (ht i hi).int _ φ)]
  exact continuous_finsetSum _ fun i hi ↦ (ht i hi).2 φ

theorem val (hf : reg f) (hc : HasCompactSupport f) :
    Lower (fun w : H1 ↦ fun x ↦ f x * value₁ w x) := by
  refine ⟨fun k w hw ↦ (hw.weaken (Nat.le_succ k)).cut hf hc,fun φ ↦ ?_⟩
  have hh : MemLp (fun x ↦ f x * φ x) 2 μ₊ :=
    ((hf.continuous.mul φ.continuous).memLp_of_hasCompactSupport
       (HasCompactSupport.mul_right hc) (μ:=volume)).restrict _
  have Hc : Continuous (fun w : H1 ↦ ⟪W1p.valueL w,hh.toLp _⟫) :=
    W1p.valueL.continuous.inner continuous_const
  refine Hc.congr fun w ↦ ?_
  rw [L2.inner_def,W1p.valueL_apply]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply]
  ring

theorem diff (hf : reg f) (hc : HasCompactSupport f) (i : I) :
    Lower (fun w : H1 ↦ fun x ↦ f x * component w i x) := by
  refine ⟨fun k w hw ↦ (hw.coordinate i).cut hf hc,fun φ ↦ ?_⟩
  have hh : MemLp (fun x ↦ (f x * φ x) • e i) 2 μ₊ :=
    (((hf.continuous.mul φ.continuous).smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.smul_right (HasCompactSupport.mul_right hc)) (μ:=volume)).restrict _
  have Hc : Continuous (fun w : H1 ↦ ⟪W1p.gradientL w,hh.toLp _⟫) :=
    W1p.gradientL.continuous.inner continuous_const
  refine Hc.congr fun w ↦ ?_
  rw [L2.inner_def,W1p.gradientL_apply]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx,real_inner_smul_right,component]
  ring

end Lower

end WallSobolev

end RobustWave
