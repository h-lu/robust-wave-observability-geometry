module

public import Solution.WallProjection

/-! Data shared throughout a spacetime patch for measuring jets and localizing the exact field. -/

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


structure AtPoint (U : Ortho.Basis B C.p C.o.2 C.ρ) (V : C.WallMap) (z : Site d) : Prop where
  profile : ProfileAt r C.p z.2 C.H
  face : C.F =ᶠ[𝓝 z] localField C.p f
  aligned : ∀ᶠ y in 𝓝 z, U.aligned y
  axes : ∀ᶠ y in 𝓝 z, fixed C.H y = 0 →
    Measurement.diff U.normal (fixed C.H) y = -1 ∧
      ∀ i, Measurement.diff (U.face.vec i) (fixed C.H) y = 0
  project : |fixed C.H z| ≤ V.M⁻¹ →
    C.wall ∧ fixed C.H (V.up (V.down z)) = 0 ∧ dist (V.up (V.down z)) z ≤ V.M * |fixed C.H z|

structure AtLabel (ξ : Vec d) (z : Site d) : Prop where
  direct : (ξ,z) ∈ interior (Patches B C.p A C.T)
  reflected : (ξ,z) ∈ interior (Patches B C.p A C.S)
  raw : ∀ D : Beam d, D.ξ = ξ → fixed C.H * C.divided D =ᶠ[𝓝 z] C.raw D

theorem at_labels : ∀ᶠ j in 𝓝 (C.v,C.o),
    j ∈ interior (Patches B C.p A C.T) ∧ j ∈ interior (Patches B C.p A C.S) := by
  have ht : (C.v,C.o) ∈ interior (Patches B C.p A C.T) := mem_interior_iff_mem_nhds.mpr C.forward.rep
  have hs : (C.v,C.o) ∈ interior (Patches B C.p A C.S) := mem_interior_iff_mem_nhds.mpr C.reverse.rep
  exact (isOpen_interior.eventually_mem ht).and (isOpen_interior.eventually_mem hs)

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem at_point (U : Ortho.Basis B C.p C.o.2 C.ρ) (V : C.WallMap) :
    ∀ᶠ z in 𝓝 C.o, C.AtPoint U V z := by
  have ha : ∀ᶠ y in 𝓝 C.o, fixed C.H y = 0 →
      Measurement.diff U.normal (fixed C.H) y = -1 ∧
        ∀ i, Measurement.diff (U.face.vec i) (fixed C.H) y = 0 := by
    by_cases hw : C.wall
    · exact C.wall_axes U hB hw
    filter_upwards [V.near] with y hy hz
    exact (hw (V.at_level hz hy).1).elim
  filter_upwards [continuousAt_snd.eventually C.profile.near,C.eq.eventuallyEq_nhds,
    (U.near C.launch C.o.1).eventually_nhds,ha.eventually_nhds,V.near] with z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem at_label : ∀ᶠ j in 𝓝 (C.v,C.o), C.AtLabel j.1 j.2 := by
  filter_upwards [C.at_labels,C.germ hB] with j hj hh
  exact ⟨hj.1,hj.2,hh⟩

end Scene

end Rays

end RobustWave
