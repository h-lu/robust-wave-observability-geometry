module

public import Solution.GuideVelocity

/-! Local control of the spreading amplitude, nonzero reflection jump and centered trace coefficients. -/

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
open Measurement
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem fast (w : Bool) (i : ColumnIndex d) :
    Fast (near C) (G.shot w i) Setup.z C.T := by
  have hl := G.label_limit hB i.1.1
  refine ⟨large C,?_,Eventually.of_forall fun _ ↦ G.high ..,⟨_,tend C⟩,?_,
    Eventually.of_forall fun _ ↦ rfl⟩
  · exact (admissible C).mono fun _ h ↦ G.valid (by linarith [h.1]) h.2
  exact ⟨‖C.v‖+1,hl.norm.eventually (ge_mem_nhds (by linarith : ‖C.v‖ < ‖C.v‖+1))⟩

theorem factor_limit (i : ColumnIndex d) :
    Tendsto (fun a ↦ Measurement.spread C.T (G.shot false i a) a.z) (near C) (𝓝 1) := by
  have ht : Tendsto (fun a ↦ (G.shot false i a).knobs) (near C) (𝓝 ((0:ℝ),(0:ℝ))) :=
    (tendsto_inv_atTop_zero.comp (large C)).prodMk_nhds (mass C)
  have hs := ht.prodMk_nhds ((G.paired hB false i).prodMk_nhds
    (tendsto_const_nhds (x:=(0:Site d))))
  have hh := ((C.T.factor_reg.comp C.T.stop_reg).continuous.tendsto _).comp hs
  rw [Function.comp_apply,Tube.stop,(C.forward.toFit.first hB).2,C.T.factor_zero] at hh
  exact hh

def unitCost (C : Scene B r f A) (U : Ortho.Basis B C.p C.o.2 C.ρ) (w : Bool)
    (z : Site d) (D : Beam d) :=
  if w then -((C.jumpAt U (D.ξ,z))⁻¹ * D.freq⁻¹) else (Measurement.spread C.T D z)⁻¹

theorem jump_tend (i : ColumnIndex d) :
    Tendsto (fun a ↦ C.jumpAt U ((G.shot true i a).ξ,a.z)) (near C) (𝓝 (2*C.sine)) := by
  rw [←C.jump_base U hB]
  exact ((C.jump_reg U).continuous.tendsto _).comp (G.paired hB true i)

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem jump_ne : 2*C.sine ≠ 0 := mul_ne_zero two_ne_zero C.sine_ne

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem le_scale {r₁ : ℝ} {G₁ : Setup d → ℝ} (hh : Tendsto G₁ (near C) (𝓝 r₁)) :
    ∀ᶠ a in near C, G₁ a ≤ a.k := by
  filter_upwards [hh.eventually (gt_mem_nhds (by linarith : r₁ < r₁+1)),
    (large C).eventually (eventually_ge_atTop (r₁+1))] with _ ha hb
  exact ha.le.trans hb

theorem bounded (w : Bool) (i : ColumnIndex d) : ∀ᶠ a in near C,
    |unitCost C U w a.z (G.shot w i a)| ≤ a.k := by
  cases w
  · have he := (G.factor_limit hB i).inv₀ one_ne_zero
    exact le_scale he.abs
  have hf : Tendsto (fun a ↦ (G.shot true i a).freq) (near C) atTop :=
    tendsto_atTop_mono (fun _ ↦ G.high ..) ((tendsto_pow_atTop (by decide : 24 ≠ 0)).comp (large C))
  have ht := (((G.jump_tend hB i).inv₀ (jump_ne (C:=C))).mul (tendsto_inv_atTop_zero.comp hf)).neg
  exact le_scale ht.abs

theorem direction (w : Bool) (i : ColumnIndex d) :
    ∀ᶠ a in near C, 0 ≤ C.H a.z.2 → C.Aimed (G.shot w i a) a.z := by
  filter_upwards [G.drift hB i.1.1,(large C).eventually (eventually_gt_atTop 0)]
    with a ha hp he
  exact ⟨hp,rfl,ha,he⟩

end Guide
end Scene

end Rays

end RobustWave
