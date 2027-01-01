module

public import Solution.HalfDense
public import TauCeti.Analysis.Sobolev.Trace.Continuous
public import TauCeti.Analysis.Sobolev.Trace.Kernel

/-! Continuous representatives of Dirichlet states vanish at every boundary point, including in dimension one. -/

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


local notation "N" => WithLp 2 (ℝ × Vec m)
local notation "P" => normalHalfSpace (E:=Vec m) 0

def closedHalf (m : ℕ) : Set (Vec (m+1)) := {x | 0 ≤ x 0}

theorem cl_half : closure (H : Set V) = closedHalf m := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx ↦ (show 0 < x 0 from hx).le)
      (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous)
  intro x hx
  have hc : Continuous (fun z : V ↦ x + z) := continuous_const.add continuous_id
  have h := hc.continuousWithinAt (x:=0) (s:=(tangentBall m : Set V)) |>.mem_closure_image
    tangent_touch
  simpa using closure_mono (image_subset_iff.mpr (tangent_inside x hx)) h

theorem trace_point {u : H₀₁} (hf : ContinuousOn f (closedHalf m))
    (hu : value₁ u.val =ᵐ[μ₊] f) (x : V) (hx : x 0 = 0) : f x = 0 := by
  let e₀ := normalJoin m
  have he := e₀.measurePreserving
  have he' := normalJoin_pre m
  let U : Wkp volume P 2 1 := Wkp.compLinearIsometryEquiv he he' 1 u.val
  have hU : U ∈ w1p0Submodule volume P 2 := by
    rw [← wkp0Submodule_one]
    apply Wkp.compLinearIsometryEquiv_mem_wkp0Submodule
    rw [wkp0Submodule_one]
    exact u.property
  have hv : value₁ U =ᵐ[volume.restrict P] (f ∘ e₀) := by
    have he'' := he.restrict_preimage (H).isOpen.measurableSet
    rw [←he'] at he''
    have hv' := Wkp.value_compLinearIsometryEquiv_ae he he' 1 u.val
    erw [Wkp.value_one,Wkp.value_one] at hv'
    exact hv'.trans (he''.quasiMeasurePreserving.ae hu)
  have hc : ContinuousOn (f ∘ e₀) {z : N | 0 ≤ z.fst} :=
    hf.comp e₀.continuous.continuousOn fun y hy ↦ by
      change 0 ≤ normalJoin m y 0
      rwa [normalJoin_zero]
  have hp : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  have h := W1p.halfSpaceTrace_apply_ae_of_continuousOn hp 0 hc hv
  rw [(W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hp 0 _).mp hU] at h
  have ht : (fun y : Vec m ↦ (f ∘ e₀) (WithLp.toLp 2 (0,y))) =ᵐ[volume] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [h,Lp.coeFn_zero ℝ 2 (volume : Measure (Vec m))] with z hz hz'
    exact hz.symm.trans hz'
  have hh : Continuous (fun y : Vec m ↦ (f ∘ e₀) (WithLp.toLp 2 (0,y))) :=
    hc.comp_continuous (by fun_prop) (fun _ ↦ (le_refl (0:ℝ)))
  have hs := congrFun (Measure.eq_of_ae_eq ht hh continuous_const) (e₀.symm x).snd
  have ha : WithLp.toLp 2 (0,(e₀.symm x).snd) = e₀.symm x :=
    WithLp.ofLp_injective 2 (Prod.ext hx.symm rfl)
  simpa only [Function.comp_apply,ha,LinearIsometryEquiv.apply_symm_apply] using hs

end WallSobolev

end RobustWave
