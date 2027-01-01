module

public import Solution.LockedLimit

/-! The transverse jump of the two phases is a smooth nonzero function of the center and ray label. -/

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
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


def slopeAt (T : Tube d) (a : Base d) := Measurement.diff U.normal (T.phi a.1) a.2
def jumpAt (a : Base d) := C.slopeAt U C.T a - C.slopeAt U C.S a

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem slope_reg (T : Tube d) : Sm (C.slopeAt U T) := by
  have he : C.slopeAt U T = fun a ↦ fderiv ℝ T.phase a (0,U.normal a.2) := by
    ext a
    exact congr_fun (Tube.slice_deriv T.phase T.phase_reg a.1 (U.normal a.2)) a.2
  rw [he]
  exact (T.phase_reg.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiff_const.prodMk ((C.normal_reg U).comp contDiff_snd))

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem jump_reg : Sm (C.jumpAt U) := (C.slope_reg U _).sub (C.slope_reg U _)

theorem jump_base : C.jumpAt U (C.v,C.o) = 2*C.sine := by
  have hu : U.normal C.o = (0,C.n) := Prod.ext rfl U.metric.self_of_nhds.2
  have he : gForm B C.p C.o.2 C.n C.n = 1 :=
    normal_one B C.launch.center C.launch.normal
  change Layer.δ (U.normal C.o) (C.T.phi C.v) C.o -
    Layer.δ (U.normal C.o) (C.S.phi C.v) C.o = _
  rw [hu,(C.forward.toFit.symbol hB).self_of_nhds C.o.1,
    (C.reverse.toFit.symbol hB).self_of_nhds C.o.1]
  dsimp only
  rw [C.L.direct hB C.sign,C.bounce hB,map_sub (gForm B C.p C.o.2),sub_apply,
    map_smul,smul_apply,he,smul_eq_mul]
  ring

structure Twin (a : Base d) : Prop where
  back : C.S.back a = C.T.back a
  first : C.T.span a = 0
  second : C.S.span a = 0
  phase : C.S.phase a = C.T.phase a

theorem twin (hw : C.wall) :
    ∀ᶠ a in 𝓝 (C.v,C.o), fixed C.H a.2 = 0 → C.Twin a := by
  have ht : Tendsto (fun a : Base d ↦ (a.1,a.2.2)) (𝓝 (C.v,C.o)) (𝓝 (C.v,C.o.2)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.snd
  filter_upwards [ht.eventually (C.forward.toFit.trace hB),ht.eventually (C.reverse.toFit.trace hB),
    continuousAt_snd.snd.eventually (C.profile.level hB C.factor (C.edge hw).1)] with a ha hb he hz
  obtain ⟨h₁,h₂,h₃⟩ := ha (he.mp hz) a.2.1
  obtain ⟨h₄,h₅,h₆⟩ := hb (he.mp hz) a.2.1
  exact ⟨h₄.trans h₁.symm,h₂,h₅,h₆.trans h₃.symm⟩

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem difference (D : Beam d) (ht : C.Twin (D.ξ,z)) :
    Measurement.gain C.T D [U.normal] z - Measurement.gain C.S D [U.normal] z = C.jumpAt U (D.ξ,z) := by
  simp only [Measurement.gain,spread,Tube.stop,ht.first,ht.second,Tube.factor_zero,Measurement.highest,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul]
  rfl

end Scene

end Rays

end RobustWave
