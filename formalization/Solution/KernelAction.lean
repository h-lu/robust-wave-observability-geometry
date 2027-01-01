module

public import Solution.KernelCenter
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Banach-valued action of a smooth kernel on compactly supported input and exact time differentiation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}
variable {ρ : Window}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {u w : ℝ → V}


def pour (v : Bool) (f : E → ℂ) (u : ℝ → V) (t : ℝ) : V :=
  ∫ s, read v (f (pt t s)) • u s

theorem section_reg (v : Bool) (hf : Sm f) (t : ℝ) :
    Sm (fun s ↦ read v (f (pt t s))) := by
  have hp : Sm (fun s : ℝ ↦ (t,s)) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using (read_smooth v hf).comp hp

omit [CompleteSpace V] in
theorem section_int (v : Bool) (hf : Sm f) (hu : Continuous u) (hc : HasCompactSupport u) (t : ℝ) :
    Integrable (fun s ↦ read v (f (pt t s)) • u s) :=
  ((section_reg v hf t).continuous.smul hu).integrable_of_hasCompactSupport hc.smul_left

omit [CompleteSpace V]
theorem action_derivative (v : Bool) (hf : Sm f) (hu : Continuous u)
    (hc : HasCompactSupport u) (t : ℝ) :
    HasDerivAt (pour v f u) (pour v (D θ f) u t) t := by
  have hg := D_reg hf θ
  have hw : Continuous fun x : ℝ × ℝ ↦ read v (D θ f (pt x.1 x.2)) • u x.2 :=
    (read_smooth v hg).continuous.smul (hu.comp continuous_snd)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=t-1) (b:=t+1)).prod hc).exists_bound_of_continuousOn
    hw.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s ↦ read v (f (pt t s)) • u s)
    (F' := fun t s ↦ read v (D θ f (pt t s)) • u s)
    (bound := (tsupport u).indicator (fun _ ↦ C))
    (Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1))
    (.of_forall fun r ↦ (section_int v hf hu hc r).aestronglyMeasurable) (section_int v hf hu hc t)
    (section_int v hg hu hc t).aestronglyMeasurable ?_
    ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator (isClosed_tsupport u).measurableSet)
    (.of_forall fun s r _ ↦ (time_D v hf r s).smul_const (u s))).2
  filter_upwards with s r hr
  by_cases h : s ∈ tsupport u
  · rw [indicator_of_mem h]
    exact hC (r,s) ⟨hr,h⟩
  rw [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h,smul_zero,norm_zero]

theorem action_smooth (v : Bool) (hf : Sm f) (hu : Continuous u) (hc : HasCompactSupport u) :
    Sm (pour v f u) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing f with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (action_derivative v hf hu hc t).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (action_derivative v hf hu hc t).differentiableAt,?_,?_⟩
    · simp
    rw [show deriv (pour v f u) = _ from funext fun t ↦ (action_derivative v hf hu hc t).deriv]
    exact ih (D_reg hf θ)

end Transmute

end RobustWave
