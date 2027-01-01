module

public import Solution.DepotTrain

/-! A column of the assembled field has polynomially bounded normalized derivatives and rapidly decreasing normalized defect. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ} {I : ι → ColumnIndex d}
  {w₀ : Bool} {U : Depot G r A} {B₀ : ι → ℕ} {c₀ : Bool}
namespace Depot.Line
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
  (h : U.Line T F w J₁ Z w₀ I)
include h


theorem side (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i))) :
    Grade W 1 c (fun i ↦ G.side (F i).l (Z i)) := by
  apply grade_factor hg (Poly.const R (exp 1))
  filter_upwards [h.center,h.live,h.room,h.properties] with i hi hl hr hp
  rw [abs_of_pos (G.side_pos ..)]
  exact hi.compare hr h.order hl hp.2.2

theorem fringe (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
    (he : ∀ᶠ i in R.l, (U.freq (J₁ i))⁻¹/2 ≤ dist (U.atChart (T.atPt i)) (U.atChart (Z i))) :
    Grade W 1 true (fun i ↦ G.side (F i).l (Z i)) := by
  have hh : Grade W 0 true (fun i ↦ exp (-U.slope*(F i).l*J₁ i)) :=
    Grade.quick (by rw [normalized_zero]; exact h.growth.2.2 _ U.slope_pos)
  have hd := hh.mul hg
  rw [zero_add,Bool.true_or] at hd
  apply grade_mono hd
  filter_upwards [h.center,h.live,h.room,h.properties,he] with i hi hl hr hp hd
  rw [abs_of_pos (G.side_pos ..)]
  exact (hi.annulus hr h.order hl hp.2.2 hd).trans (le_abs_self _)

theorem approximate (hB : Admissible B)
    (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
    (ha : c₀ = true → Tendsto B₀ R.l atTop) :
    ApproxField B (fixed r) T (c₀ || c) (fun i ↦ A.atMass (F i).N)
      (fun i ↦ Kit.amplitude G (F i) (B₀ i) (J₁ i) (Z i) •
        U.column (F i) w (J₁ i) (Z i) w₀ (I i)) := by
  have hh := (h.reduce ha).mul (h.side hg)
  rw [zero_add] at hh
  apply h.train.approximate (I:=I) (w₀:=w₀) hB hh
  intro he
  have ht := (h.reduce ha).mul (h.fringe hg (he.mono fun _ hi ↦ le_of_not_gt hi))
  rw [zero_add,Bool.or_true] at ht
  exact ht

end Depot.Line

end Rays

end RobustWave
