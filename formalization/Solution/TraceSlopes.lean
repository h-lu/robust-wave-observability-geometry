module

public import Solution.TraceBend

/-! At launch the two wall slopes are opposite and the jump of the face slope has a fixed ratio. -/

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


def n := unitOut B C.p C.ρ C.o.2
def sine := component B C.p C.ρ C.o.2 (label B C.p C.o.2 C.v)
def height (T : Tube d) := fixed C.H ∘ T.flow
def cost (T : Tube d) := C.F ∘ T.flow

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem height_reg (T : Tube d) : Sm (C.height T) :=
  C.profile.reg.comp T.flow_reg.snd

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem cost_reg (T : Tube d) : Sm (C.cost T) := C.smooth.comp T.flow_reg

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem sine_ne : C.sine ≠ 0 := right_ne_zero_of_mul (show 0 < C.σ*C.sine from C.sign).ne'

theorem bounce :
    C.M.velocity (C.v,C.o.2) = C.v - (2*C.sine) • C.n := by
  rw [(C.M.at_base hB).self_of_nhds,C.sign.mirror C.launch.center C.launch.nonzero C.L.sign]
  simp [toUnit,C.launch.unit,sine,n]

theorem height_slopes (hw : C.wall) :
    Vertical.sec (C.height C.T) ((C.v,C.o),0) = -C.sine ∧
    Vertical.sec (C.height C.S) ((C.v,C.o),0) = C.sine := by
  have aux {σ : ℝ} {L : Lens B C.p C.o.2 C.v C.ρ σ} {T : Tube d} (h : Fit L T) :
      Vertical.sec (C.height T) ((C.v,C.o),0) = -gForm B C.p C.o.2 C.n (L.velocity (C.v,C.o.2)) := by
    have hd := (C.profile.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (h.source_velocity hB).snd
    dsimp only [nullV] at hd
    rw [h.initial.self_of_nhds,C.profile.normal hB C.factor (C.edge hw).1] at hd
    rw [Vertical.sec_zero (C.height_reg _)]
    exact (Vertical.last_deriv (C.height_reg _) _ _).unique hd
  have he : gForm B C.p C.o.2 C.n C.v = C.sine := by
    rw [sine,component,label_at C.launch,gForm_symm]; rfl
  have hu : gForm B C.p C.o.2 C.n C.n = 1 :=
    normal_one B C.launch.center C.launch.normal
  rw [aux C.forward.toFit,aux C.reverse.toFit,C.L.direct hB C.sign,C.bounce hB,
    map_sub,map_smul,smul_eq_mul,hu,he]
  exact ⟨rfl,by ring⟩

theorem cost_jump :
    Vertical.sec (C.cost C.T) ((C.v,C.o),0) - Vertical.sec (C.cost C.S) ((C.v,C.o),0) =
      2*C.sine*fderiv ℝ C.F C.o (0,C.n) := by
  have aux {σ : ℝ} {L : Lens B C.p C.o.2 C.v C.ρ σ} {T : Tube d} (h : Fit L T) :
      Vertical.sec (C.cost T) ((C.v,C.o),0) =
        fderiv ℝ C.F C.o (nullV (L.velocity (C.v,C.o.2))) := by
    rw [Vertical.sec_zero (C.cost_reg _)]
    have hd := (h.slope hB _ C.smooth).self_of_nhds
    rw [h.base hB] at hd
    exact hd
  rw [aux C.forward.toFit,aux C.reverse.toFit,C.L.direct hB C.sign,C.bounce hB,←map_sub,
    show nullV C.v - nullV (C.v - (2*C.sine) • C.n) = (2*C.sine) • ((0,C.n) : Site d)
      by simp [nullV,Prod.smul_mk,Prod.mk_sub_mk],map_smul,smul_eq_mul]

end Scene

end Rays

end RobustWave
