module

public import Solution.HalfOrders
public import TauCeti.Analysis.Sobolev.Wkp.Classical

/-! Restriction to a fixed unit ball after translation along the closed half-space. The norm bound is independent of the point, including points on the wall. -/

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


def tangentBall (m : ℕ) : Opens (Vec (m+1)) := ⟨ball (axis 0) 1,isOpen_ball⟩
local notation "O" => tangentBall m

theorem tangent_inside (x : V) (hx : 0 ≤ x 0) :
    (O : Set V) ⊆ (fun z ↦ x + z) ⁻¹' (H : Set V) := by
  intro z hz
  have h := (PiLp.norm_apply_le (z - axis 0) 0).trans_lt
    (show ‖z - axis 0‖ < 1 from (dist_eq_norm z _ ▸ (show dist z (axis 0) < 1 from hz)))
  simp [PiLp.sub_apply,axis,Real.norm_eq_abs,abs_lt] at h
  change 0 < x 0 + z 0
  linarith

theorem tangent_touch : (0 : V) ∈ closure (O : Set V) := by
  change (0 : V) ∈ closure (ball (axis 0) 1)
  rw [closure_ball _ one_ne_zero]
  simp [mem_closedBall,axis]

theorem lp_shift {E : Type*} [NormedAddCommGroup E] {g : V → E}
    (hg : MemLp g 2 μ₊) {x : V} (hx : 0 ≤ x 0) :
    lpNorm (fun z ↦ g (x+z)) 2 (volume.restrict (O : Set V)) ≤ lpNorm g 2 μ₊ := by
  have hp := (measurePreserving_add_left volume x).restrict_preimage (H).isOpen.measurableSet
  unfold lpNorm
  rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp]
  apply ENNReal.toReal_mono (by rw [eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp]; exact hg.eLpNorm_ne_top)
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (tangent_inside x hx) le_rfl)

theorem local_ball {U : Hs k} (hf : ContDiff ℝ k f) (he : Wkp.value k U =ᵐ[μ₊] f)
    (x : V) (hx : 0 ≤ x 0) :
    ∃ z : Wkp volume O 2 k,
      Wkp.value k z =ᵐ[volume.restrict O] (fun y ↦ f (x+y)) ∧ ‖z‖ ≤ (k+1:ℝ) * ‖U‖ := by
  have h : ContDiff ℝ k (fun y ↦ f (x+y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  obtain ⟨z,hz⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu:=volume)
    (Omega:=O) (p:=2) k isOpen_univ h.contDiffOn (isCompact_closedBall (axis 0) 1)
    ball_subset_closedBall (subset_univ _)
  refine ⟨z,hz,(Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k z h.contDiffOn hz).trans ?_⟩
  have h' : ∀ i ∈ Finset.range (k+1), lpNorm
      (iteratedFDeriv ℝ i (fun y ↦ f (x+y))) 2 (volume.restrict (O : Set V)) ≤ ‖U‖ := by
    intro i hi
    rw [iteratedFDeriv_comp_add_left']
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (lp_shift (Wkp.memLp_iteratedFDeriv_of_contDiffOn k U hf.contDiffOn he i hi') hx).trans
      (Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn k U hf.contDiffOn he i hi')
  exact (Finset.sum_le_sum h').trans_eq (by simp)

end WallSobolev

end RobustWave
