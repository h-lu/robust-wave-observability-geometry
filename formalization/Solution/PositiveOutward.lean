module

public import Solution.CollarProjection

/-! A positive outward derivative gives a comparison with the projected endpoint, uniformly in additional parameters. -/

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


namespace WallChart
variable {W W' : WallChart B} {r r' : X} {z : Vec d}

variable {g : X → X × ℝ}

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Here.outside (h : W.Here x) :
    ∀ᶠ y in 𝓝 x, W.c.symm y ∉ B.D → 0 < (W.read y).2 := by
  have hb := h.2.1
  have hd := W.A.normal_reg (b:=(x,0)) hB hb.1 hb.2.1 hb.2.2.2.1
  have hf := hb.2.1.contDiffAt.comp (x,(0:ℝ)) hd
  have hg : 0 < fderiv ℝ (W.ρ ∘ W.A.alongNormal W.ρ) (x,0) (0,1) := by
    rw [fderiv_comp _ (hb.2.1.differentiable (by simp) _) (hd.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,h.1.normal_df hB hb,h.1.normal_zero]
    simp only [one_smul,zero_add]
    exact Flight.unit_positive hb
  have hh := fiber_monotone (hf.of_le (m:=1) (by simp)) hg
  filter_upwards [h.read_tend.eventually hh,h.unpack,h.read_here,hb.2.2.2.2]
    with y hy hs hm hd
  intro hn
  by_contra! hu
  have he := hy.2 hu
  simp only [Function.comp_apply,hs.2.1,hm.1.normal_zero,hs.2.2] at he
  exact hn (hd.mpr he)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

theorem Here.increase (h : W.Here x) {S : E × Vec d → ℝ}
    (hS : ContDiffAt ℝ 1 S (a,x)) (hp : 0 < fderiv ℝ S (a,x) (0,unitOut B W.p W.ρ x)) :
    ∀ᶠ z in 𝓝 (a,x), W.c.symm z.2 ∉ B.D → S (z.1,(W.read z.2).1) ≤ S z := by
  let F := fun z : (E × Vec d) × ℝ ↦ (z.1.1,W.A.alongNormal W.ρ (z.1.2,z.2))
  let z₀ := ((a,x),(0:ℝ))
  have he : F z₀ = (a,x) := Prod.ext rfl (h.1.normal_zero _)
  have hb := h.2.1
  have hd := W.A.normal_reg (b:=(x,0)) hB hb.1 hb.2.1 hb.2.2.2.1
  let l := (ContinuousLinearMap.fst ℝ E (Vec d)).comp (ContinuousLinearMap.fst ℝ (E × Vec d) ℝ)
  let m := ((ContinuousLinearMap.snd ℝ E (Vec d)).comp
    (ContinuousLinearMap.fst ℝ (E × Vec d) ℝ)).prod (ContinuousLinearMap.snd ℝ (E × Vec d) ℝ)
  have hF : SmAt F z₀ := l.contDiff.contDiffAt.prodMk
    (hd.comp z₀ (f:=m) m.contDiff.contDiffAt)
  have h₁ : ContDiffAt ℝ 1 S (F z₀) := he.symm ▸ hS
  have hh : fderiv ℝ F z₀ (0,1) = (0,unitOut B W.p W.ρ x) := by
    have hh := l.hasFDerivAt.prodMk ((hd.differentiableAt (by simp)).hasFDerivAt.comp z₀
      m.hasFDerivAt)
    change fderiv ℝ (fun z ↦ (l z,(W.A.alongNormal W.ρ ∘ m) z)) z₀ _ = _
    rw [hh.fderiv,ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      h.1.normal_df hB hb,show m (0,1) = (0,1) from rfl]
    simp only [one_smul,zero_add]
    rfl
  have h₂ : 0 < fderiv ℝ (S ∘ F) z₀ (0,1) := by
    rwa [fderiv_comp _ (h₁.differentiableAt one_ne_zero) (hF.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,he,hh]
  have he' := fiber_monotone (h₁.comp z₀ (hF.of_le (by simp))) h₂
  have hr := h.read_tend.comp (continuousAt_snd (p:=(a,x))).tendsto
  have ht : Tendsto (fun z : E × Vec d ↦ ((z.1,(W.read z.2).1),(W.read z.2).2))
      (𝓝 (a,x)) (𝓝 z₀) :=
    (continuousAt_fst.tendsto.prodMk_nhds (continuousAt_fst.tendsto.comp hr)).prodMk_nhds
      (continuousAt_snd.tendsto.comp hr)
  filter_upwards [ht.eventually he',continuousAt_snd.eventually h.unpack,
    continuousAt_snd.eventually h.read_here,continuousAt_snd.eventually (h.outside hB)]
    with z hs hu hm hn
  intro hy
  have hw := hs.1 (hn hy).le
  simpa only [Function.comp_apply,F,hm.1.normal_zero,Prod.mk.eta,hu.2.1] using hw

end WallChart

end Rays

end RobustWave
