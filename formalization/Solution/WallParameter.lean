module

public import Solution.StationaryFront
public import Solution.WallRates
public import Solution.WallGradient

/-! The signed normal parameter agrees on overlapping charts and is negative on the physical interior. -/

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
variable {ρ σ : Vec d → ℝ} {q : X} {g : X → X × ℝ} {r : X → ℝ}
variable {W : WallChart B}
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation "Iᵣ" => 𝓘(ℝ, ℝ)
open WallChart
open Lorentz Repair


variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem WallChart.Here.inside (h : W.Here x) :
    ∀ᶠ y in 𝓝 x, W.c.symm y ∈ interior B.D → (W.read y).2 < 0 := by
  have hb := h.2.1
  have hd := W.A.normal_reg (b:=(x,0)) hB hb.1 hb.2.1 hb.2.2.2.1
  have hf := hb.2.1.contDiffAt.comp (x,(0:ℝ)) hd
  have hg : 0 < fderiv ℝ (W.ρ ∘ W.A.alongNormal W.ρ) (x,0) (0,1) := by
    rw [fderiv_comp _ (hb.2.1.differentiable (by simp) _) (hd.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,h.1.normal_df hB hb,h.1.normal_zero]
    simp only [one_smul,zero_add]
    exact Flight.unit_positive hb
  have hh := fiber_monotone (hf.of_le (m:=1) (by simp)) hg

  filter_upwards [h.read_tend.eventually hh,h.unpack,h.read_here,hb.2.2.2.2,hb.near]
    with y hy hs hm hd hn
  intro hi
  by_contra! hu
  have he := hy.1 hu
  simp only [Function.comp_apply,hs.2.1,hm.1.normal_zero,hs.2.2] at he
  exact (hn (le_antisymm (hd.mp (interior_subset hi)) he)).wall.2 hi

theorem WallChart.Here.normal (h : W.Here x) :
    fderiv ℝ (fun y ↦ (W.read y).2) x (unitOut B W.p W.ρ x) = 1 := by
  let f (s : ℝ) := W.A.alongNormal W.ρ (x,s)
  have hf : HasFDerivAt f _ 0 :=
    ((W.A.normal_reg (b:=(x,0)) hB h.2.1.1 h.2.1.2.1 h.2.1.2.2.2.1).differentiableAt
      (by simp)).hasFDerivAt.comp 0 ((hasFDerivAt_const x (0:ℝ)).prodMk (hasFDerivAt_id _))
  have h₀ : f 0 = x := h.1.normal_zero _
  have hv : fderiv ℝ f 0 1 = unitOut B W.p W.ρ x := by
    rw [hf.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      h.1.normal_df hB h.2.1]
    simp
  let a := fun y ↦ (W.read y).2
  have he : a ∘ f =ᶠ[𝓝 0] id := by
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
      h.2.2.2] with s hs
    change W.inv (W.A.alongNormal W.ρ (x,s), W.ρ x) = (x,s) at hs
    rw [h.2.1.2.2.1] at hs
    exact congr_arg Prod.snd hs
  have ha : DifferentiableAt ℝ a (f 0) := by
    rw [h₀]
    exact (h.unpack.self_of_nhds.1.differentiableAt (by simp)).snd
  have ht := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) (1:ℝ)
  rw [fderiv_comp _ ha hf.differentiableAt,ContinuousLinearMap.comp_apply,hv,h₀,fderiv_id] at ht
  exact ht

theorem WallChart.Agrees.parameter (hg : Agrees B g) (hp : p ∈ frontier B.D) :
    ∀ᶠ y in 𝓝 p, ContMDiffAt (Iₑ d) Iᵣ ∞ (fun x ↦ -(g x).2) y ∧
     (y ∈ interior B.D → (g y).2 < 0) ∧ (y ∉ B.D → 0 < (g y).2) := by
  obtain ⟨W,hW⟩ := exists_at hB hp
  have ht := W.c.continuousAt hW.1
  filter_upwards [(hg p hp W hW).eventually_nhds,W.c.open_source.eventually_mem hW.1,
    ht.eventually hW.2.unpack,ht.eventually (hW.2.inside hB),ht.eventually (hW.2.outside hB)]
    with y he hy hs hi ho
  rw [W.c.left_inv hy] at hi ho
  have he' : (fun x ↦ -(g x).2) =ᶠ[𝓝 y] fun x ↦ -(W.read (W.c x)).2 :=
    he.mono fun _ h ↦ congrArg (fun z : X × ℝ ↦ -z.2) h
  rw [he.self_of_nhds]
  refine ⟨?_,hi,ho⟩
  have hc : ContMDiffAt (Iₑ d) (Iₑ d) ∞ W.c y :=
    contMDiffOn_chart.contMDiffAt (W.c.open_source.mem_nhds hy)
  exact ((hs.1.snd.contMDiffAt.comp y hc).neg).congr_of_eventuallyEq he'

theorem WallChart.Agrees.normal (hg : Agrees B g) (hp : p ∈ frontier B.D)
    (he : r =ᶠ[𝓝 p] fun y ↦ -(g y).2) : normalD B r p = -1 := by
  obtain ⟨W,hW⟩ := exists_at hB hp
  have hb := hW.2.2.1
  have hr := (hg.parameter hB hp).self_of_nhds.1.congr_of_eventuallyEq he
  rw [hB.normalD_chart hp hW.1 (hb.2.1.differentiable (by simp) _) hb.2.2.2.1
    hb.2.2.1 hb.2.2.2.2 hr]
  have ht : Tendsto W.c.symm (𝓝 (W.c p)) (𝓝 p) := by
    simpa only [W.c.left_inv hW.1] using (W.c.symm.continuousAt hb.1).tendsto
  have hh : r ∘ W.c.symm =ᶠ[𝓝 (W.c p)] -(fun y ↦ (W.read y).2) := by
    filter_upwards [ht.eventually he,ht.eventually (hg p hp W hW),
      W.c.open_target.eventually_mem hb.1] with y hv hy hz
    change r (W.c.symm y) = -(W.read y).2
    rw [hv,hy]
    simp only [value,W.c.right_inv hz]
  have ha : DifferentiableAt ℝ (fun y ↦ (W.read y).2) (W.c p) :=
    (hW.2.unpack.self_of_nhds.1.differentiableAt (by simp)).snd
  change fderiv ℝ (r ∘ W.c.symm) (W.c p) (unitOut B W.p W.ρ (W.c p)) = -1
  rw [hh.fderiv_eq,ha.hasFDerivAt.neg.fderiv,neg_apply,hW.2.normal hB]

end Rays

end RobustWave
