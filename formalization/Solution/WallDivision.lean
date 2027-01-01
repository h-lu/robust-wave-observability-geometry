module

public import Solution.SpatialCompass

/-! The smooth ambient Dirichlet quotient is globally defined and unique even at the zero level. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {z : ℝ × X} {a₁ b₁ u₁ : ℝ × X → ℝ} {t : ℝ}


omit [IsManifold Iₘ ∞ X] in
theorem dense_factor (hB : Admissible B) (hr : Factor B r) (z : ℝ × X) :
    ∃ᶠ y in 𝓝 z, fixed r y ≠ 0 := by
  by_cases hz : fixed r z = 0
  · have hx := (hr.zero (p:=z.2) hz).1
    have hi : z.2 ∈ closure (interior B.D) := by
      rw [hB.2.2.2.1,←hB.2.2.2.1,←closure_closure,hB.2.2.2.1]
      exact hx
    intro h
    have ht : Tendsto (fun x ↦ (z.1,x)) (𝓝 z.2) (𝓝 z) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    obtain ⟨x,hx,hv⟩ := ((mem_closure_iff_frequently.mp hi).and_eventually (ht.eventually h)).exists
    exact hv (hr.inner _ hx).ne'
  exact fun h ↦ h.self_of_nhds hz

omit [IsManifold Iₘ ∞ X] in
theorem unique_at (hB : Admissible B) (hr : Factor B r)
    (ha : ContinuousAt a₁ z) (hb : ContinuousAt b₁ z)
    (he : fixed r * a₁ =ᶠ[𝓝 z] fixed r * b₁) : a₁ z = b₁ z := by
  apply tendsto_nhds_unique_of_frequently_eq ha.tendsto hb.tendsto
  exact ((dense_factor hB hr z).and_eventually he).mono fun _ hh ↦
    mul_left_cancel₀ hh.1 hh.2

theorem divide_local (hB : Admissible B) (hr : Factor B r) (hu : Reg u₁)
    (hw : ∀ t, ∀ q ∈ frontier B.D, u₁ (t,q) = 0) (z : ℝ × X) :
    ∃ a, Local (d:=d+1) a z ∧ fixed r * a =ᶠ[𝓝 z] u₁ := by
  let p := z.2
  let w := coord (d:=d+1) p z
  have hx : w.2 ∈ (chartAt V p).target := mem_chart_target _ _
  obtain ⟨R,hR⟩ := hr.profile hx
  obtain ⟨J⟩ := (hR.regular hB hr w.1).method (hR.reg.comp contDiff_snd)
  obtain ⟨f,hf,he⟩ := Waves.extend_germ (f:=localField p u₁)
    ((target_near (z:=w) hx).mono fun _ hy ↦ local_regular hy (hu _))
  let U := {y : ℝ × V | f y = localField p u₁ y ∧ R y.2 = r ((chartAt V p).symm y.2)}
  have hU : U ∈ 𝓝 w := he.and (continuousAt_snd.eventually hR.eq)
  have hd : ∀ᶠ y in 𝓝 w, fixed R y * J.apply f y = f y := by
    filter_upwards [J.divide U hU] with y hy
    apply hy f hf
    intro s hs ha
    rw [hs.1]
    exact hw _ _ (hr.zero (hs.2.symm.trans ha))
  have hq : z.2 ∈ (chartAt V p).source := mem_chart_source _ _
  have hc := (coord_regular (z:=z) hq).continuousAt
  refine ⟨J.apply f ∘ coord p,?_,?_⟩
  · filter_upwards [continuousAt_snd.eventually ((chartAt V p).open_source.mem_nhds hq)] with y hy
    exact coord_regular_comp hy (J.reg hf).contDiffAt
  filter_upwards [hc.eventually hd,hc.eventually hU,
    continuousAt_snd.eventually ((chartAt V p).open_source.mem_nhds hq)] with y hy ht hs
  have hh : fixed R (coord p y) = fixed r y := by
    rw [fixed,ht.2]
    exact congrArg (fixed r) (decode_coord hs)
  rw [Pi.mul_apply,Function.comp_apply,←hh,hy,ht.1]
  exact congrArg u₁ (decode_coord hs)

theorem divide_global (hB : Admissible B) (hr : Factor B r) (hu : Reg u₁)
    (hw : ∀ t, ∀ q ∈ frontier B.D, u₁ (t,q) = 0) :
    ∃ a, Reg a ∧ fixed r*a = u₁ := by
  choose a ha he using divide_local hB hr hu hw
  let f (z) := a z z
  refine ⟨f,fun z ↦ (ha z).reg.congr_of_eventuallyEq ?_,funext fun z ↦ (he z).eq_of_nhds⟩
  filter_upwards [(ha z).eventually_nhds,(he z).eventuallyEq_nhds] with y hy hh
  exact unique_at (a₁:=a y) (b₁:=a z) hB hr (ha y).reg.continuousAt (Local.reg hy).continuousAt ((he y).trans hh.symm)

end Recovery

end RobustWave
