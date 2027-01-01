module

public import Solution.GuideCarrier

/-! The prescribed incidence data and the reflected data satisfy the phase and covector identities simultaneously. -/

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


def basePoint (i : ColumnIndex d) (a : Setup d) := G.base a.z a.k i

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem length_eq (w : Bool) (i : ColumnIndex d) :
    ∀ᶠ a in near C, ratio i.1.2 / (G.shot w i a).freq = (a.k^24)⁻¹ :=
  ((large C).eventually (eventually_gt_atTop 0)).mono fun _ hk ↦ G.inverse hk

theorem alignment (w : Bool) (i : ColumnIndex d) :
    ∀ᶠ a in near C, U.aligned a.z ∧ C.incidentSymbol ((G.shot w i a).ξ,a.z) ∧
      C.L.velocity ((G.shot w i a).ξ,a.z.2) = U.F a.z.2 (G.ray a.z a.k i.1.1) :=
  ((tend C).eventually (U.near C.launch C.o.1)).and
    (((G.paired hB w i).eventually (C.symbol_near hB)).and (G.velocity hB i.1.1))

theorem plain (i : ColumnIndex d) :
    ∀ᶠ a in near C, Locked U.full LinearIsometry.id C.T i.2 (G.basePoint i a)
      (G.shot false i a) [] a.z := by
  filter_upwards [G.alignment hB false i] with a ha
  apply C.direct_lock U _ ha.1 ha.2.1 ha.2.2
  simpa only [turn,Bool.false_eq_true,ite_false,List.length_nil,Nat.cast_zero,zero_mul]
    using! G.phase (w₀:=false) (z:=a.z) (k:=a.k) (m:=a.m) (i:=i)

theorem incident (i : ColumnIndex d) :
    ∀ᶠ a in near C, Locked U.face U.axis.axes C.T i.2 (G.basePoint i a)
      (G.shot true i a) [U.normal] a.z := by
  filter_upwards [G.alignment hB true i] with a ha
  apply C.direct_lock U _ ha.1 ha.2.1 ha.2.2
  simpa only [turn,ite_true,List.length_cons,List.length_nil,zero_add,Nat.cast_one,one_mul]
    using! G.phase (w₀:=true) (z:=a.z) (k:=a.k) (m:=a.m) (i:=i)

def edge (C : Scene B r f A) := near C ⊓ 𝓟 {a : Setup d | fixed C.H a.z = 0}

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem edge_le : edge C ≤ near C := inf_le_left

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem wall : ∀ᶠ a in edge C, fixed C.H a.z = 0 :=
  eventually_inf_principal.mpr (Eventually.of_forall fun _ hh ↦ hh)

theorem twin (hw : C.wall) (i : ColumnIndex d) :
    ∀ᶠ a in edge C, C.Twin ((G.shot true i a).ξ,a.z) :=
  eventually_inf_principal.mpr ((G.paired hB true i).eventually (C.twin hB hw))

theorem reflected (hw : C.wall) (i : ColumnIndex d) :
    ∀ᶠ a in edge C, Locked U.face U.axis.axes C.S i.2 (G.basePoint i a)
      (G.shot true i a) [U.normal] a.z := by
  filter_upwards [G.twin hB hw i,((G.paired hB true i).eventually
    (C.same_face U hB hw)).filter_mono edge_le,(G.incident hB i).filter_mono edge_le,wall]
    with a ht he hd hz
  exact C.transfer U ht (he hz) hd

theorem return_fast (hw : C.wall) (i : ColumnIndex d) :
    Fast (edge C) (G.shot true i) Setup.z C.S := by
  obtain ⟨hl,hv,hh,⟨z,hz⟩,⟨M,hm⟩,hc⟩ := G.fast hB true i
  exact ⟨hl.mono_left edge_le,hv.filter_mono edge_le,hh.filter_mono edge_le,
    ⟨z,hz.mono_left edge_le⟩,⟨M,hm.filter_mono edge_le⟩,
    (G.twin hB hw i).mono fun _ h ↦ h.back.symm⟩

end Guide
end Scene

end Rays

end RobustWave
