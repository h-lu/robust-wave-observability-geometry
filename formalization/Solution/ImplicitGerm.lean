module

public import Solution.GermInverse

/-! A smooth implicit equation on a neighborhood with both directions of the local equivalence. -/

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

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a : E}

variable [CompleteSpace E] [CompleteSpace F] {f : E × F → F} {b : F}

omit [CompleteSpace E] [CompleteSpace F] in
theorem block_bijective {L : E × F →L[ℝ] F} (hd : Function.Bijective (fun v ↦ L (0,v))) :
    Function.Bijective (fun q : E × F ↦ (q.1,L q)) := by
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,he⟩ := he
    have hv : ((0:E),v-v') = (u,v) - (u,v') := by simp [Prod.mk_sub_mk]
    have ht := hd.1 (a₁:=v-v') (a₂:=0) (by
      change L (0,v-v') = L (0,0)
      rw [hv,map_sub,he,sub_self,show ((0:E),(0:F)) = 0 from rfl,map_zero])
    rw [sub_eq_zero] at ht
    rw [ht]
  · rintro ⟨u,v⟩
    obtain ⟨w,hw⟩ := hd.2 (v-L (u,0))
    change L (0,w) = v - L (u,0) at hw
    refine ⟨(u,0)+(0,w),Prod.ext (by simp) ?_⟩
    change L ((u,0)+(0,w)) = v
    rw [map_add,hw,add_sub_cancel]

theorem implicit_branch
    (hf : ∀ᶠ z in 𝓝 (a,b), SmAt f z)
    (hd : Function.Bijective (fun v ↦ fderiv ℝ f (a,b) (0,v))) :
    ∃ g : E → F, g a = b ∧ (∀ᶠ y in 𝓝 a, SmAt g y ∧ f (y,g y) = f (a,b)) ∧
      ∀ᶠ z in 𝓝 (a,b), f z = f (a,b) → g z.1 = z.2 := by
  let H := fun z ↦ (z.1,f z)
  have he : ∀ᶠ z in 𝓝 (a,b), SmAt H z := hf.mono fun _ h ↦ contDiffAt_fst.prodMk h
  have hi : Function.Bijective (fderiv ℝ H (a,b)) := by
    have hh := (hasFDerivAt_id (𝕜:=ℝ) (a,b)).fst.prodMk
      (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ H (a,b) = _ from hh.fderiv]
    exact block_bijective hd
  obtain ⟨k,hk⟩ := inverse he hi
  let c := f (a,b)
  have ht : Tendsto (fun y : E ↦ (y,c)) (𝓝 a) (𝓝 (H (a,b))) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  refine ⟨fun y ↦ (k (y,c)).2,congr_arg Prod.snd hk.at_point,?_,?_⟩
  · filter_upwards [ht.eventually hk.1] with y hy
    have h₁ : (k (y,c)).1 = y := congr_arg Prod.fst hy.2
    have h₂ : f (k (y,c)) = c := congr_arg Prod.snd hy.2
    refine ⟨(hy.1.comp y (f:=fun y ↦ (y,c)) (contDiffAt_id.prodMk contDiffAt_const)).snd,?_⟩
    have hh : (y,(k (y,c)).2) = k (y,c) := Prod.ext h₁.symm rfl
    rwa [hh]
  filter_upwards [hk.2] with z hz
  intro hc
  have hh : H z = (z.1,c) := Prod.ext rfl hc
  rw [←hh,hz]

end Rays

end RobustWave
