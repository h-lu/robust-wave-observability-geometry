module

public import Solution.SelectionMode

/-! A common lower-bound transfer statement for the two stages of coefficient selection. -/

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
namespace Mode
open Measurement Scene
open Select (ColumnIndex)
variable {n : ℕ} {C : Scene B r f A} (D₀ : Mode d n) (P : C.Panel)
  {l h k m σ α : ℝ} {i : ColumnIndex d} {q : ℝ × X} {a₀ : Guide.Setup d}
  {W₁ W₂ : ℝ × X → ℝ}

variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {Y : ι → Guide.Setup d} {I : ι → ColumnIndex d} {S L : ι → ℝ} {c : Bool}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


variable {F V H : Family ι X} {P}

omit [T2Space X] in
theorem field_jets (hr : Factor B r) (hf : Jets T 1 c F) :
    Jets T 1 c (fun j ↦ D₀.field r (F j)) := by
  by_cases he : D₀.flag
  · simpa only [field,ite_eq_left he] using hf
  have he' := (Jets.fixed T (Local.of_reg hr.fixed_reg)).mul hf
  simpa only [field,ite_eq_right he,zero_add,Bool.false_or] using! he'

theorem recover (hB : Admissible B) (ht : Packet.Thin R) (hq : P.Coordinates T)
    (hl : Poly R L) (hv : T.get H =ᶠ[R.l] W.val)
    (he : ∀ᶠ j in R.l, D₀.flag → r (T.atPt j).2 = 0) (hw : ApproxField B (fixed r) T false V F)
    (hu : UnitAt W 0 (fun j ↦ (Select.reading
      (D₀.measure P (L j) ((H j (T.atPt j))⁻¹) (F j) (T.atPt j))).size)) :
    UnitAt W 0 (T.get fun j ↦ size B (F j) (H j)) := by
  have h' : UnitAt W 0 (Panel.observes C.p (D₀.frame P) T L (fun j ↦ D₀.field r (F j))) := by
    constructor
    · filter_upwards [hu.1,hv] with j hj h
      change H j (T.atPt j) = W.val j at h
      rw [h] at hj
      exact hj
    apply hu.2.congr
    filter_upwards [hv] with j h
    change H j (T.atPt j) = W.val j at h
    simp only [normalized_zero,Pi.inv_apply,h]; rfl
  clear hu
  cases D₀
  · exact hq.wall hB ht hl hv (he.mono fun _ h ↦ h rfl) hw h'
  exact hq.full hB ht hl hv hw.field h'

end Mode

end Rays

end RobustWave
