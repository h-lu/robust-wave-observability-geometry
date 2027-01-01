module

public import Solution.KernelParts

/-! Commuting negative acceleration through the compact transmutation integral, with its exact error. -/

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


omit [CompleteSpace V]
theorem exchange (ht : 0 < T) (v : Bool) (N : ℝ) (hu : Sm u) (hc : HasCompactSupport u) (t : ℝ) :
    Modes.boost (pour v (wave 0 0 T N) u) t - pour v (wave 0 0 T N) (Modes.boost u) t -
      N^2 • pour v (wave 0 0 T N) u t = pour v (residue T N) u t := by
  let f := wave 0 (0:Vec 1) T N
  have hf : Sm f := wave_reg _ _ ht _
  rw [pour_boost v hf hu.continuous hc,parts_twice v hf hu hc,sub_neg_eq_add,add_comm,←sub_eq_add_neg]
  have hs := section_int v (D_reg (D_reg hf ξ) ξ) hu.continuous hc t
  have hd := section_int v (D_reg (D_reg hf θ) θ) hu.continuous hc t
  have hi := (section_int v hf hu.continuous hc t).smul (N^2)
  unfold pour
  rw [← integral_sub hs hd,← integral_smul]
  erw [← integral_sub (hs.sub hd) hi]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [Pi.sub_apply,Pi.smul_apply,← mul_smul,← sub_smul,f,one_dimensional ht]

def crop (ρ : Window) (u : ℝ → V) (s : ℝ) := ρ s • u s

theorem crop_smooth (ρ : Window) (hu : Sm u) : Sm (crop ρ u) := ρ.contDiff.smul hu

theorem crop_support (ρ : Window) (u : ℝ → V) : HasCompactSupport (crop ρ u) :=
  ρ.hasCompactSupport.smul_right

def fringe (ρ : Window) (u : ℝ → V) := Modes.boost (crop ρ u) - crop ρ (Modes.boost u)

theorem fringe_reg (ρ : Window) (hu : Sm u) : Sm (fringe ρ u) :=
  (Modes.boost_smooth (crop_smooth ρ hu)).sub (crop_smooth _ (Modes.boost_smooth hu))

theorem fringe_support (ρ : Window) (u : ℝ → V) : HasCompactSupport (fringe ρ u) :=
  (crop_support ρ u).deriv.deriv.neg.sub (crop_support _ _)

theorem fringe_zero (ρ : Window) (u : ℝ → V) (hs : |s| < ρ.rIn ∨ ρ.rOut < |s|) :
    fringe ρ u s = 0 := by
  rcases hs with hi|ho
  · have he : crop ρ u =ᶠ[𝓝 s] u := by
      filter_upwards [(continuous_abs.tendsto s).eventually (gt_mem_nhds hi)] with y hy
      rw [crop,ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hy.le),one_smul]
    rw [fringe,Pi.sub_apply,crop,ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hi.le),one_smul,Modes.boost,Modes.boost,
        he.deriv.deriv_eq,sub_self]
  have ho' : s ∉ tsupport ρ := by
    rw [ρ.tsupport_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact ho.not_ge
  have he : crop ρ u =ᶠ[𝓝 s] 0 := by
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds ho'] with y hy
    simp [crop,image_eq_zero_of_notMem_tsupport hy]
  simp only [fringe,Pi.sub_apply,crop,image_eq_zero_of_notMem_tsupport ho',zero_smul,sub_zero]
  change Modes.boost (crop ρ u) s = 0
  rw [Modes.boost,he.deriv.deriv_eq]
  simp

end Transmute

end RobustWave
