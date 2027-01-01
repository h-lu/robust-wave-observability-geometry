module

public import Solution.TraceTangency

/-! The moving normal and tangent directions differentiate the physical defining function at the wall. -/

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


omit hB [IsManifold (Iₑ d) ∞ X] in
theorem fixed_reg : Sm (fixed C.H) := C.profile.reg.comp contDiff_snd

theorem inward (hw : C.wall) :
    ∀ᶠ z in 𝓝 C.o, fixed C.H z = 0 → ∀ v : Site d,
      Layer.δ v (fixed C.H) z = -gForm B C.p z.2 (unitOut B C.p C.ρ z.2) v.2 := by
  filter_upwards [continuousAt_snd.eventually C.profile.near,
    continuousAt_snd.eventually (C.profile.level hB C.factor (C.edge hw).1),
    continuousAt_snd.eventually (C.edge hw).1.near] with z hp he hb hz v
  have h := (C.profile.reg.differentiable (by simp) z.2).hasFDerivAt.comp z
    (hasFDerivAt_id (𝕜:=ℝ) z).snd
  rw [Layer.δ,show fderiv ℝ (fixed C.H) z = _ from h.fderiv]
  exact hp.normal hB C.factor (hb (he.mp hz)) _

theorem wall_axes (hw : C.wall) :
    ∀ᶠ z in 𝓝 C.o, fixed C.H z = 0 →
      Measurement.diff U.normal (fixed C.H) z = -1 ∧
      ∀ i, Measurement.diff (U.face.vec i) (fixed C.H) z = 0 := by
  filter_upwards [C.inward hB hw, U.near C.launch C.o.1] with z hi hu hz
  have hh (x : Site d) : Measurement.diff (U.push x) (fixed C.H) z =
      -⟪U.axis.normal,x.2⟫ := by
    rw [Measurement.diff,hi hz,←hu.2.2]
    exact congr_arg Neg.neg (hu.2.1 _ _)
  constructor
  · rw [Ortho.Basis.normal,hh,real_inner_self_eq_norm_sq,U.axis.unit,one_pow]
  intro i
  have he := hh (Select.Screen.up U.axis.axes (basisST i))
  change _ = -⟪U.axis.normal,U.axis.axes (basisST i).2⟫ at he
  rw [U.axis.orthogonal,neg_zero] at he
  exact he

theorem tangent (hw : C.wall) : U.face.Tangent (fixed C.H) C.o :=
  (C.flat_reg hB).and ((C.wall_axes U hB hw).mono fun _ h hz ↦ (h hz).2)

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem normal_reg : Sm U.normal := U.push_reg _

end Scene

end Rays

end RobustWave
