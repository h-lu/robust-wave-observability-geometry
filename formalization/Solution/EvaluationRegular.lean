module

public import Solution.EvaluationOperator

/-! Reflected point evaluation depends smoothly on the spatial point as an operator, to every order allowed by the input Sobolev order. -/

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

open Reflect
local notation "D₊" => closedHalf m
local notation "L" => Lp ℝ 2 μ₊
variable {U Z : Wkp volume (upper m) 2 k} {x : Vec (m+1)} {C : ℝ} {b : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] Wkp volume (upper m) 2 k}
    {S : E →L[ℝ] Wkp volume (upper m) 2 (k+1)}
    {A : Vec (m+1) → E →L[ℝ] ℝ}
    {D : Fin (m+1) → Vec (m+1) → E →L[ℝ] ℝ}
local notation "Op" => E →L[ℝ] ℝ


set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 600000 in
theorem combine_bound (hD : ∀ i, Bounded (D i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖combine D x‖ ≤ C := by
  choose a ha hb using hD
  let P := fun i ↦ (EuclideanSpace.proj i : V →L[ℝ] ℝ)
  refine ⟨∑ i, ‖P i‖ * a i,Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (ha i),
    fun x ↦ ?_⟩
  have hn := norm_sum_le Finset.univ (fun i ↦ (P i).smulRight (D i x))
  refine hn.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact (ContinuousLinearMap.norm_smulRight_apply (P i) (D i x)).trans_le
    (mul_le_mul_of_nonneg_left (hb i x) (norm_nonneg _))

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 600000 in
theorem combine_reg (hD : ∀ i, ContDiff ℝ l (D i)) : ContDiff ℝ l (combine D) := by
  apply contDiff_clm_apply_iff.mpr
  intro y
  simp only [combine_apply]
  exact ContDiff.sum fun i _ ↦ (contDiff_const (c:=y i)).smul (hD i)

theorem children (hS : ∀ u, Compact (S u)) (hk : m+1 ≤ k) (b : ℕ) :
    ∃ D : I → V → Op, (∀ i : I, Realizes (step S i) (index b i) (D i)) ∧ ∀ i, Bounded (D i) := by
  have hc (i : I) (u : E) : Compact (step S i u) := (hS u).diff i
  choose D hd hb using fun i ↦ exists_ev (hc i) hk (index b i)
  exact ⟨D,hd,hb⟩

theorem realize_cont (hS : ∀ u, Compact (S u)) (hk : m+1 ≤ k) (ha : Realizes S b A) :
    Continuous A := by
  obtain ⟨D,hd,hD⟩ := children hS hk b
  obtain ⟨M,hM,h⟩ := combine_bound hD
  exact (point hS hk ha hd).continuous hM h

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 600000 in
theorem realize_diff (hS : ∀ u, Compact (S u)) (hk : m+2 ≤ k) (ha : Realizes S b A)
    (hd : ∀ i : I, Realizes (step S i) (index b i) (D i)) (x : V) :
    HasFDerivAt A (combine D x) x := by
  cases k with
  | zero => omega
  | succ k =>
    have hh : ∀ i, ContDiff ℝ (0:ℕ) (D i) := fun i ↦ contDiff_zero.mpr
      (realize_cont (fun u ↦ (hS u).diff i) (by omega) (hd i))
    exact (point hS (by omega) ha hd).strong (combine_reg hh).continuous x

set_option synthInstance.maxHeartbeats 85000 in
set_option maxHeartbeats 600000 in
theorem realize_reg (hT : ∀ u, Compact (T u)) (hk : m+2+l ≤ k) (ha : Realizes T b A) :
    ContDiff ℝ l A := by
  induction l generalizing k T b A with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact contDiff_zero.mpr (realize_cont hT (by omega) ha)
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨D,hd,_⟩ := children hT (by omega) b
      have he := realize_diff hT (by omega) ha hd
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (he x).differentiableAt,by simp,?_⟩
      rw [show fderiv ℝ A = combine D from funext fun x ↦ (he x).fderiv]
      exact combine_reg fun i ↦ ih (fun u ↦ (hT u).diff i) (by omega) (hd i)

end WallSobolev

end RobustWave
