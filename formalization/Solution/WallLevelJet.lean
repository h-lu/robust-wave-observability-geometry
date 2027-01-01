module

public import Solution.BoundaryCurvature
public import Solution.SubmersionError

/-! The local defining function and its first derivative along a curve form a submersion at every wall rest state. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}
variable {ρ σ : Vec d → ℝ} {q : X}


def jetPair (ρ : Vec d → ℝ) (a : Phase d) : ℝ × ℝ :=
  (ρ a.1,fderiv ℝ ρ a.1 a.2)

theorem jet_reg (hρ : Sm ρ) : Sm (jetPair ρ) :=
  (hρ.comp contDiff_fst).prodMk
    (((hρ.fderiv_right (m:=∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd)

theorem jet_zero (hρ : Sm ρ) (x : Vec d) (a : Phase d) :
    fderiv ℝ (jetPair ρ) (x,0) a = (fderiv ℝ ρ x a.1,fderiv ℝ ρ x a.2) := by
  have hd := (hρ.differentiable (by simp) x).hasFDerivAt.comp (x,(0:Vec d))
    (left d).hasFDerivAt
  have ht := ((hρ.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt.comp
    (x,(0:Vec d)) (left d).hasFDerivAt
  have hh := hd.prodMk (ht.clm_apply (right d).hasFDerivAt)
  have he := DFunLike.congr_fun hh.fderiv a
  simp only [ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply,show right d (x,0) = 0 from rfl,map_zero,add_zero] at he
  exact he

theorem Boundary.jet_sub (h : Boundary B p ρ x) :
    ∃ L : (ℝ × ℝ) →L[ℝ] Phase d, ∀ z, fderiv ℝ (jetPair ρ) (x,0) (L z) = z := by
  obtain ⟨v,hv⟩ := positive_direction h.2.2.2.1
  let e := (fderiv ℝ ρ x v)⁻¹ • v
  have he : fderiv ℝ ρ x e = 1 := by simp [e,hv.ne']
  let L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e)
  refine ⟨L,fun z ↦ ?_⟩
  rw [jet_zero h.2.1]
  change (fderiv ℝ ρ x (z.1 • e),fderiv ℝ ρ x (z.2 • e)) = _
  simp [he]

def bend (B : Body d X) (p : X) (ρ : Vec d → ℝ) (a : Phase d) :=
  spaceHess B p a.1 ρ a.2 a.2

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Boundary.bend_reg (h : Boundary B p ρ x) (v : Vec d) : SmAt (bend B p ρ) (x,v) := by
  have hd := h.2.1.fderiv_right (m:=∞) (by simp)
  have ht := hd.fderiv_right (m:=∞) (by simp)
  have h₁ : SmAt (fun a : Phase d ↦ Γ B p a.1) (x,v) :=
    (force_smooth hB h.1).comp (x,v) (f:=Prod.fst) contDiffAt_fst
  have h₂ := (h₁.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd
  unfold bend spaceHess
  simp only [gamma_eq]
  exact (((ht.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).contDiffAt.sub
    ((hd.comp contDiff_fst).contDiffAt.clm_apply
      h₂)

end Rays

end RobustWave
