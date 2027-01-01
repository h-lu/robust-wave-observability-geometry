module

public import Solution.GlobalEvaluation
public import Solution.GraphDensity

/-! Smooth representatives recover the original Dirichlet state in the energy completion. Both the state and its wall value are identified, prior to any wave calculation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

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

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X] [MeasurableSpace X]
    {B : Body (m+1) X} [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {C : Piece B} {hB : Admissible B}
    {x : X} {y : Vec (m+1)}
open WallSobolev

open Dirichlet
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "Hₙ" => H₀ hB n
variable {p : ℕ} {U : H₀ hB n}


open Core

namespace Plateau
variable (R : Plateau C)

def partialState (hU : Regular U) (i : Fin n) : Core hB n :=
  axisTest hB i (R.smooth (hU.showAt C i)) (fun _ hx ↦ R.push_zero hB (hU.zero C i) hx)

theorem converges (hU : Regular U) (i : Fin n) {u : ℕ → Core hB n}
    (hu : Tendsto (fun j ↦ embed hB n (u j)) atTop (𝓝 U)) :
    Tendsto (fun j ↦ C.part i (u j)) atTop (𝓝 (valL hB n (R.partialState hU i))) := by
  obtain ⟨M,hM,h⟩ := C.factor_bound hB
  have ht := ((W1p0.valueL.comp (C.zoom hB i)).continuous.tendsto U).comp hu
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply,Piece.zoom_embed,
    W1p0.valueL_apply] at ht
  have he : (volume : Measure V).restrict C.Ω ≤ μ₊ :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr C.le_upper) le_rfl
  obtain ⟨hl,hl'⟩ := l2_restricted_compare he he
    (tendsto_const_nhds (x:=value₁ (C.zoom hB i U).val)) ht
    (fun _ ↦ (C.showAt_value i le_rfl (hU.orders _)).filter_mono (ae_mono he))
    (fun j ↦ C.full_value i (u j)) EventuallyEq.rfl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := hl'.const_mul (Real.sqrt M)
  rw [mul_zero] at hh
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hh
  rw [norm_sub_rev,partialState,R.error_norm i (u j) (hU.showAt C i) (hU.zero C i)]
  exact R.push_error hB hM.le h i (u j) (hU.showAt _ _) (hl j)

end Plateau

def Core.repL (hB : Admissible B) (n : ℕ) : Core hB n →ₗ[ℝ] X → Vec n where
  toFun := Core.rep
  map_add' := Core.rep_add
  map_smul' := Core.rep_smul

namespace Dirichlet.Atlas
variable (Y : Atlas B)

def state (hU : Regular U) : Core hB n :=
  ∑ j, ∑ i, (Y.mask j).partialState hU i

theorem realizes (hU : Regular U) : embed hB n (Y.state hU) = U := by
  obtain ⟨u,hu⟩ := sequence_dense (dense_embed hB n) U
  apply H₀.value_injective hB n
  rw [H₀.value_embed,state,map_sum]
  simp_rw [map_sum]
  have hv := ((H₀.value hB n).continuous.tendsto U).comp hu
  simp only [Function.comp_def,H₀.value_embed,regroup Y.patch Y.unity,Finset.sum_apply] at hv
  exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ ↦
    tendsto_finsetSum _ fun i _ ↦ (Y.mask j).converges hU i hu) hv

theorem represents (hU : Regular U) (i : Fin n) (x : X) :
    (Y.state hU).rep x i = Y.paint i U x := by
  change (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ) ((Core.repL hB n (Y.state hU)) x) = _
  simp only [state,map_sum,Finset.sum_apply,paint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Core.repL,Plateau.partialState,onAxis,axis]

end Dirichlet.Atlas

end RobustWave
