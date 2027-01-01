module

public import Solution.IncidentDefect

/-! A cutoff column yields a weighted approximate field whenever its weight is rapid through the cutoff region. -/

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
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


def flatZone (C : Scene B r f A) (T : Track d X W) (Y : ι → Guide.Setup d)
    (S : ι → ℝ) (j : ι) := dist (coord C.p (T.atPt j)) (Y j).z < (S j)⁻¹/2

namespace Train
variable {P} (hT : P.Train T Y S)
include hT

theorem weighted (ha : Grade W 1 c L) :
    Jets T 1 c (fun j ↦ L j • P.column w₀ (I j) (Y j) (S j)) := by
  simpa only [add_zero,Bool.or_false] using!
    (Jets.parameter T ha).mul (hT.column (I:=I) (w₀:=w₀))

theorem interior_defect (hB : Admissible B) (hh : ∀ᶠ j in R.l, flatZone C T Y S j) :
    Jets T 0 true (fun j ↦ defect B (fixed r * P.column w₀ (I j) (Y j) (S j))
      (A.atMass (Y j).m)) := by
  let D (j) := P.ray w₀ (I j) (Y j)
  have he : ∀ᶠ j in R.l, C.AtLabel (D j).ξ (coord C.p (T.atPt j)) :=
    (hT.valid.and hT.covered).mono fun _ h ↦ h.1.sound h.2.2
  apply (raw_error (T:=T) (D₀:=D) hB hT.range hT.limit.1 he).congr
  filter_upwards [hT.valid,hT.covered,hh] with j hj hq hc
  exact (defect_germ B _ (hj.restore (i:=I j) (w₀:=w₀) hq hc)).symm

theorem approximate (hB : Admissible B) (ha : Grade W 1 c L)
    (fringe : (∀ᶠ j in R.l, ¬ flatZone C T Y S j) → Grade W 1 true L) :
    ApproxField B (fixed r) T c (fun j ↦ A.atMass (Y j).m)
      (fun j ↦ L j • P.column w₀ (I j) (Y j) (S j)) := by
  have hr : Local (d:=d) (fixed r) T.limit := Local.of_reg C.factor.fixed_reg
  rcases hT.thin.split (flatZone C T Y S) with hh|hh
  · refine ⟨hT.weighted ha,?_⟩
    have hd := hT.interior_defect (I:=I) (w₀:=w₀) hB hh
    apply ((Jets.parameter T ha.forget).mul hd).congr
    filter_upwards [((Jets.fixed T hr).mul (hT.column (I:=I) (w₀:=w₀))).reg] with j hj
    filter_upwards [hj.eventually_nhds] with z hz
    rw [mul_smul_comm]
    exact (Local.scale_defect hz B _ (L j)).symm
  exact ApproxField.negligible hB hr (A.rates T hT.mass) (hT.weighted (fringe hh))
end Train

end Panel
end Scene

end Rays

end RobustWave
