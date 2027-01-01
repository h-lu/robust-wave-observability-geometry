module

public import Solution.PanelNormal

/-! Transfer of physical smallness to the full set of chart measurements, and the extra wall derivative estimate. -/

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
open Select (ColumnIndex)
namespace Panel
variable {C} (P : C.Panel) {k m σ τ : ℝ} {i : ColumnIndex d} {w₀ : Bool}
  {g h : Site d → ℝ} {q : ℝ × X} {a₀ : Guide.Setup d}

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {Y : ι → Guide.Setup d} {I : ι → ColumnIndex d} {S L : ι → ℝ} {c : Bool}

variable {F H V : Family ι X} {P} (hB : Admissible B)
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
def inChart (p : X) (F : Family ι X) := fun i ↦ localField (d:=d) p (F i)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
def Coordinates (P : C.Panel) (T : Track d X W) := ∀ᶠ i in R.l, T.atPt i ∈ P.outer

theorem Coordinates.source (hq : P.Coordinates T) (ht : Packet.Thin R) :
    T.limit.2 ∈ (chartAt (Vec d) C.p).source := by
  have := ht.live
  exact (show T.limit ∈ P.outer from P.compact.isClosed.mem_of_tendsto T.tend hq).1

include hB

theorem Coordinates.normal (hq : P.Coordinates T)
    (he : ∀ᶠ j in R.l, r (T.atPt j).2 = 0)
    (hw : ApproxField B (fixed r) T false V F) (hc : Collapsed B T F) :
    Grade W 1 true (fun j ↦ diff P.U.normal (localField C.p (F j)) (coord C.p (T.atPt j))) := by
  have hr := (Jets.fixed T (Local.of_reg C.factor.fixed_reg)).wave hB
  apply (((hc.value.mul hr.value).sub hw.defect.value).smul (1/2)).congr
  filter_upwards [hq,he,hw.field.reg] with j hj hr hf
  exact (Panel.normal (V:=V j) hj hr hf).symm

theorem Coordinates.loss (hq : P.Coordinates T) (ht : Packet.Thin R)
    (hw : Jets T 1 false F) (hc : Collapsed B T F) :
    let Z := T.chart (hq.source ht)
    let D := inChart (d:=d) C.p F
    Grade W 1 true (Z.get D) ∧
    Grade W 2 true (Z.get fun k ↦ P.U.full.square (D k)) ∧
    Grade W 3 true (Z.get fun k ↦ P.U.full.mix (D k) (P.U.full.square (D k))) ∧
    Grade W 4 true (Z.get fun k ↦ P.U.full.square (P.U.full.square (D k))) := by
  have he := (hq.and hw.reg).mono fun i hi ↦
    P.U.identities hB hi.2 hi.1.1 (P.smooth _ hi.1.2).aligned
  exact ⟨hc.value.congr (he.mono fun _ h ↦ h.1.symm),
    hc.square.congr (he.mono fun _ h ↦ h.2.1.symm),
    hc.mixed.congr (he.mono fun _ h ↦ h.2.2.1.symm),
    hc.last.congr (he.mono fun _ h ↦ h.2.2.2.symm)⟩

end Panel
end Scene

end Rays

end RobustWave
