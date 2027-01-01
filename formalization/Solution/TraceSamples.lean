module

public import Solution.TraceDirections

/-! At a wall center the entire measured two-jet is the negative normal derivative of the unsubdivided wave pair, restricted tangentially. -/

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


theorem normal_read (hw : C.wall) :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 → fixed C.H a.2 = 0 →
      Measurement.diff U.normal (C.raw D) a.2 = -C.divided D a.2 := by
  filter_upwards [C.germ hB,continuousAt_snd.eventually (C.wall_axes U hB hw)]
    with a hg hu D hd hz
  rw [←(diff_congr U.normal (hg D hd)).eq_of_nhds,diff_mul U.normal C.fixed_reg
    (C.divided_reg D),Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hz,(hu hz).1]
  ring

theorem face_read (hw : C.wall) :
    ∀ᶠ a in 𝓝 (C.v,C.o), ∀ D : Beam d, D.ξ = a.1 → fixed C.H a.2 = 0 → ∀ l h : ℝ,
      U.face.sample l h (C.divided D) a.2 =
        U.face.sample l (-h) (Measurement.diff U.normal (C.raw D)) a.2 := by
  have hh := C.tangent U hB hw
  unfold Measurement.Frame.Tangent at hh
  filter_upwards [(C.normal_read U hB hw).eventually_nhds,
    continuousAt_snd.eventually hh.eventually_nhds] with a hu ht D hd hz l h
  have hne : Sm (Measurement.diff U.normal (C.raw D)) :=
    diff_reg (C.normal_reg U) (C.raw_reg D)
  have he : Measurement.Frame.Along (fixed C.H) a.2 (C.divided D)
      ((-1:ℝ) • Measurement.diff U.normal (C.raw D)) := by
    have hm : Tendsto (fun y ↦ (a.1,y)) (𝓝 a.2) (𝓝 a) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hm.eventually hu] with y hy h
    rw [Pi.smul_apply,neg_one_smul,hy D hd h,neg_neg]
  rw [U.face.trace he ht C.fixed_reg (C.divided_reg D) (contDiff_const.smul hne) hz,
    U.face.scale hne,U.face.param,neg_one_mul]

end Scene

end Rays

end RobustWave
