module

public import Solution.GermInverse

/-! A smooth symmetric form with a vanishing radial row has zero first jet wherever the radial vector vanishes transversally. -/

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
abbrev TwoForm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F →L[ℝ] F →L[ℝ] ℝ


theorem df_ap {T : E → F →L[ℝ] G} {U : E → F} (hT : SmAt T a) (hU : SmAt U a) (c : E) :
    fderiv ℝ (fun b ↦ T b (U b)) a c =
      T a (fderiv ℝ U a c) + fderiv ℝ T a c (U a) := by
  rw [((hT.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hU.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem df_fixed {T : E → F →L[ℝ] G} (hT : SmAt T a) (c : E) (v : F) :
    fderiv ℝ (fun b ↦ T b v) a c = fderiv ℝ T a c v := by
  rw [df_ap hT contDiffAt_const,fderiv_const_apply,zero_apply,map_zero,zero_add]

variable {T : E → TwoForm F} {U : E → F}

def Radial (T : E → TwoForm F) (U : E → F) (a : E) : Prop :=
  SmAt T a ∧ SmAt U a ∧ T a (U a) = 0 ∧ ∀ v w, T a v w = T a w v

theorem radial_first (h : ∀ᶠ b in 𝓝 a, Radial T U b) (c : E) :
    T a (fderiv ℝ U a c) + fderiv ℝ T a c (U a) = 0 := by
  have he : (fun b ↦ T b (U b)) =ᶠ[𝓝 a] fun _ ↦ 0 := h.mono fun _ hb ↦ hb.2.2.1
  have hr := h.self_of_nhds
  rw [←df_ap hr.1 hr.2.1,he.fderiv_eq,fderiv_const_apply,zero_apply]

theorem radial_zero (h : ∀ᶠ b in 𝓝 a, Radial T U b)
    (hu : U a = 0) (hd : Function.Surjective (fderiv ℝ U a)) : T a = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨c,rfl⟩ := hd v
  simpa [hu] using radial_first h c

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
theorem radial_second (h : ∀ᶠ b in 𝓝 a, Radial T U b)
    (hu : U a = 0) (hd : Function.Surjective (fderiv ℝ U a)) (c e : E) :
    fderiv ℝ T a c (fderiv ℝ U a e) + fderiv ℝ T a e (fderiv ℝ U a c) = 0 := by
  have hr := h.self_of_nhds
  have hf := hr.1
  have hg := hr.2.1
  have hj : SmAt (fun b ↦ fderiv ℝ T b e) a :=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have hk : SmAt (fun b ↦ fderiv ℝ U b e) a :=
    (hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have h₁ := ((hf.clm_apply hk).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hj.clm_apply hg).differentiableAt (by simp)).hasFDerivAt
  have he : (fun b ↦ (0 : F →L[ℝ] ℝ)) =ᶠ[𝓝 a]
      fun b ↦ T b (fderiv ℝ U b e) + fderiv ℝ T b e (U b) :=
    h.eventually_nhds.mono fun _ hb ↦ (radial_first hb e).symm
  have hh := DFunLike.congr_fun ((h₁.fun_add h₂).congr_of_eventuallyEq he).fderiv c
  simp only [fderiv_const_apply,zero_apply,add_apply,df_ap hf hk,df_ap hj hg,hu,
    radial_zero h hu hd,map_zero,zero_add,add_zero] at hh
  exact hh.symm

theorem radial_jet (h : ∀ᶠ b in 𝓝 a, Radial T U b)
    (hu : U a = 0) (hd : Function.Surjective (fderiv ℝ U a)) :
    T a = 0 ∧ fderiv ℝ T a = 0 := by
  refine ⟨radial_zero h hu hd,?_⟩
  have hsym (c : E) (v w : F) : fderiv ℝ T a c v w = fderiv ℝ T a c w v := by
    have he : (fun b ↦ T b v w) =ᶠ[𝓝 a] fun b ↦ T b w v := h.mono fun _ hb ↦ hb.2.2.2 v w
    have ht := h.self_of_nhds.1
    have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) c
    rwa [df_fixed (ht.clm_apply contDiffAt_const),df_fixed ht,
      df_fixed (ht.clm_apply contDiffAt_const),df_fixed ht] at hh
  let L := fderiv ℝ U a
  have hskew (c e : E) (w : F) : fderiv ℝ T a c (L e) w + fderiv ℝ T a e (L c) w = 0 :=
    DFunLike.congr_fun (radial_second h hu hd c e) w
  refine ContinuousLinearMap.ext fun c ↦ ContinuousLinearMap.ext fun v ↦
    ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨e,rfl⟩ := hd v
  obtain ⟨b,rfl⟩ := hd w
  change fderiv ℝ T a c (L e) (L b) = 0
  linarith only [hsym c (L e) (L b),hsym e (L c) (L b),hsym b (L c) (L e),
    hskew c e (L b),hskew e b (L c),hskew b c (L e)]

end Rays

end RobustWave
