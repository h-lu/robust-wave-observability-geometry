module

public import Solution.NormalInverse

/-! Unit normal geodesics agree across an overlap even if the two levels defining the wall are unrelated. -/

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


variable [IsManifold (Iₑ d) ∞ X]

theorem Boundary.unit_map (h : Boundary B p ρ x)
    (hs : x ∈ (changeChart p q).source)
    (h' : Boundary B q σ (changeChart p q x)) :
    fderiv ℝ (changeChart p q) x (unitOut B p ρ x) =
      unitOut B q σ (changeChart p q x) := by
  let T := changeChart (d:=d) p q
  have ht := (changeChart_smooth hs).differentiableAt (by simp)
  have hr := h.2.1.differentiable (by simp) x
  have hd := h'.2.1.differentiable (by simp) (T x)
  have hn : fderiv ℝ (σ ∘ T) x ≠ 0 := by
    rw [fderiv_comp _ hd ht]
    intro he
    apply h'.2.2.2.1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨w,rfl⟩ := (changeChart_bijective hs).2 v
    exact DFunLike.congr_fun he w
  have hh : ∀ᶠ z in 𝓝 x, ρ z ≤ 0 → (σ ∘ T) z ≤ 0 := by
    filter_upwards [changeChart_inv hs,h.2.2.2.2,ht.continuousAt.eventually h'.2.2.2.2]
      with z hz hz' hz''
    intro he
    have hm := hz'.mpr he
    rw [hz] at hm
    exact hz''.mp hm
  obtain ⟨c,hc,he⟩ := defining_proportional (hd.comp x ht) hr h'.2.2.1 h.2.2.1 hn h.2.2.2.1 hh
  rw [fderiv_comp _ hd ht] at he
  exact unitOut_change B hs hc (sharp_transport B hs he)

namespace Flight
variable {A : Flight B p x} {A' : Flight B q y} {z₀ : Vec d}
theorem shoot_map {r : Vec d} (h : Boundary B p ρ r) (hs : r ∈ (changeChart p q).source)
    (h' : Boundary B q σ (changeChart p q r)) (t : ℝ) :
    tangentMapChart p q (shoot B p ρ (r,t)) = shoot B q σ (changeChart p q r,t) := by
  simp only [tangentMapChart,shoot,map_smul,h.unit_map hs h']

theorem Prepared.normal_map (hB : Admissible B) (h : A.Prepared z₀) (hb : Boundary B p ρ z₀)
    (hs : z₀ ∈ (changeChart p q).source) (h' : A'.Prepared (changeChart p q z₀))
    (hb' : Boundary B q σ (changeChart p q z₀)) :
    ∀ᶠ b in 𝓝 (z₀,(0:ℝ)), ρ b.1 = 0 →
      σ (changeChart p q b.1) = 0 ∧
      changeChart p q (A.alongNormal ρ b) = A'.alongNormal σ (changeChart p q b.1,b.2) := by
  have hr := (hB.unit_reg hb.1 hb.2.1.contDiffAt hb.2.2.2.1).continuousAt
  have ht : Tendsto (shoot B p ρ) (𝓝 (z₀,0)) (𝓝 (z₀,0)) := by
    have hc : ContinuousAt (unitOut B p ρ ∘ Prod.fst) (z₀,(0:ℝ)) := hr.comp continuousAt_fst
    have hh : ContinuousAt (shoot B p ρ) (z₀,0) :=
      continuousAt_fst.prodMk_nhds (continuousAt_snd.smul hc)
    simpa only [show shoot B p ρ (z₀,0) = (z₀,0) by simp [shoot]] using hh.tendsto
  have hu : ∀ᶠ z in 𝓝 z₀, ρ z = 0 →
      Boundary B p ρ z ∧ z ∈ (changeChart p q).source ∧ Boundary B q σ (changeChart p q z) := by
    have he := (changeChart p q).continuousAt hs
    filter_upwards [hb.near,(changeChart p q).open_source.eventually_mem hs,
      changeChart_inv hs,he.eventually hb'.2.2.2.2.eventually_nhds,he.eventually hb'.near]
      with z hz hz' hi hg hn
    intro h0
    have hw := (hz h0).wall
    rw [hi] at hw
    have hmem := (hz h0).2.2.2.2.self_of_nhds.mpr h0.le
    rw [hi] at hmem
    have hσ : σ (changeChart p q z) = 0 := by
      refine le_antisymm (hg.self_of_nhds.mp hmem) ?_
      by_contra! hneg
      apply hw.2
      apply mem_interior_iff_mem_nhds.mpr
      let C := chartAt (Vec d) q
      have hw' := changeChart_target hz'
      have hf := C.continuousAt (C.map_target hw') |>.tendsto
      rw [C.right_inv hw'] at hf
      filter_upwards [hf.eventually hg,hf.eventually (hb'.2.1.continuous.continuousAt.eventually
        (gt_mem_nhds hneg)),C.open_source.eventually_mem (C.map_target hw')] with u hu hv hu'
      exact C.left_inv hu' ▸ hu.mpr hv.le
    exact ⟨hz h0,hz',hn hσ⟩
  filter_upwards [ht.eventually (h.trans hB hs h'),continuousAt_fst.eventually hu] with b htr hb
  intro h0
  obtain ⟨h₁,h₂,h₃⟩ := hb h0
  refine ⟨h₃.2.2.1,?_⟩
  rw [shoot_map h₁ h₂ h₃] at htr
  exact congr_arg Prod.fst htr

end Flight

end Rays

end RobustWave
