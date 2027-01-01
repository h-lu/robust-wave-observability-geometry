module

public import Solution.PanelGenerators

/-! A selected full or tangential reading forces polynomial nondegeneracy of the four physical quotient generators. -/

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


variable {n : ℕ}
open Select (reading)

def observes (p : X) (D : Frame d n) (T : Track d X W) (L : ι → ℝ) (F : Family ι X) (k : ι) :=
  (reading (D.sample (L k) (W.val k)⁻¹ (localField p (F k)) (coord p (T.atPt k)))).size

include hB

theorem Coordinates.wall (hq : P.Coordinates T) (ht : Packet.Thin R)
    (hl : Poly R L) (hv : T.get H =ᶠ[R.l] W.val)
    (he : ∀ᶠ j in R.l, r (T.atPt j).2 = 0) (hw : ApproxField B (fixed r) T false V F)
    (hu : UnitAt W 0 (observes C.p P.U.face T L F)) :
    UnitAt W 0 (T.get fun j ↦ size B (F j) (H j)) := by
  by_contra h
  have hc := collapsed ht hv h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hq.loss hB ht hw.field hc
  have hj := hw.field.chart (hq.source ht)
  have hn := hq.normal hB he hw hc
  exact (P.U.loss hj h₁ h₂ h₃ h₄ hn).reject ht hj hl hu

theorem Coordinates.full (hq : P.Coordinates T) (ht : Packet.Thin R)
    (hl : Poly R L) (hv : T.get H =ᶠ[R.l] W.val) (hw : Jets T 1 false F)
    (hu : UnitAt W 0 (observes C.p P.U.full T L (fun j ↦ fixed r * F j))) :
    UnitAt W 0 (T.get fun j ↦ size B (F j) (H j)) := by
  by_contra h
  have hr : Local (d:=d) (fixed r) T.limit := Local.of_reg C.factor.fixed_reg
  have hc := (collapsed ht hv h).multiply hB hr hw
  have hu' : Jets T 1 false (fun j ↦ fixed r * F j) := (Jets.fixed T hr).mul hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hq.loss hB ht hu' hc
  have hj := hu'.chart (hq.source ht)
  have hf : P.U.full.Loss (T.chart (hq.source ht)) (inChart C.p (fun j ↦ fixed r * F j)) :=
    ⟨h₁,h₂,h₃,_,h₄,Eventually.of_forall fun _ ↦ le_rfl⟩
  exact hf.reject ht hj hl hu

end Panel
end Scene

end Rays

end RobustWave
