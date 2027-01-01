module

public import Solution.OpticalScene

/-! The uniform wall identity for all nearby directions, and cancellation at germs outside the ray supports. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem flat_reg : ∀ᶠ z in 𝓝 C.o, Divide.Regular (fixed C.H) z :=
  (C.profile.regular hB C.factor _).near (C.profile.reg.comp contDiff_snd)

theorem wall_trace :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 → fixed C.H a.2 = 0 → C.raw D a.2 = 0 := by
  by_cases hw : C.wall
  · have ht : Tendsto (fun y : Base d ↦ (y.1,y.2.2)) (𝓝 (C.v,C.o)) (𝓝 (C.v,C.o.2)) :=
      continuousAt_fst.prodMk_nhds continuousAt_snd.snd
    filter_upwards [ht.eventually (C.forward.toFit.reflection hB C.reverse.toFit),
      continuousAt_snd.snd.eventually (C.profile.level hB C.factor (C.edge hw).1)]
      with y hr he D hd hz
    rw [raw,ite_eq_left hw]
    exact hr (he.mp hz) y.2.1 D hd
  filter_upwards [continuousAt_snd.snd.eventually
    (C.profile.reg.continuous.continuousAt.eventually_ne (C.away hw).ne')] with y hy _ _ h
  exact (hy h).elim

theorem restore :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 →
      fixed C.H a.2 * C.divided D a.2 = C.raw D a.2 := by
  obtain ⟨U,hU,V,hV,he⟩ := mem_nhds_prod_iff.mp (C.wall_trace hB)
  filter_upwards [continuousAt_fst.eventually hU,
    continuousAt_snd.eventually (C.method.divide V hV)] with a ha hb D hd
  exact hb (C.raw D) (C.raw_reg D) (fun y hy ↦ he (show (a.1,y) ∈ U ×ˢ V from ⟨ha,hy⟩) D hd)

theorem germ :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 →
      fixed C.H * C.divided D =ᶠ[𝓝 a.2] C.raw D := by
  filter_upwards [(C.restore hB).eventually_nhds] with a ha D hd
  have ht : Tendsto (fun y ↦ (a.1,y)) (𝓝 a.2) (𝓝 a) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually ha).mono fun _ h ↦ h D hd

theorem vanishing :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 →
      C.raw D =ᶠ[𝓝 a.2] 0 → C.divided D =ᶠ[𝓝 a.2] 0 := by
  filter_upwards [C.germ hB,continuousAt_snd.eventually (C.flat_reg hB)]
    with a ha hr D hd hz
  exact hr.support (C.profile.reg.comp contDiff_snd) (C.divided_reg D) ((ha D hd).trans hz)
end Scene

end Rays

end RobustWave
