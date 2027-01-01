module

public import Solution.PanelRecovery

/-! Two measurements of the same physical quotient, with the correct number of spatial parameters for each. -/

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


set_option genCtorIdx false in
inductive Mode (d : ℕ) : ℕ → Type
  | wall : Mode d (d-1)
  | bulk : Mode d d

namespace Mode
open Measurement
variable {n : ℕ} {C : Scene B r f A} (D₀ : Mode d n) (P : C.Panel)

def flag : {n : ℕ} → Mode d n → Bool
  | _, .wall => true
  | _, .bulk => false

def frame : {n : ℕ} → Mode d n → Frame d n
  | _, .wall => P.U.face
  | _, .bulk => P.U.full

def axes : {n : ℕ} → Mode d n → Vec n →ₗᵢ[ℝ] Vec d
  | _, .wall => P.U.axis.axes
  | _, .bulk => LinearIsometry.id

def up : {n : ℕ} → Mode d n → Site n → Site d
  | _, .wall => P.V.up
  | _, .bulk => id

def down : {n : ℕ} → Mode d n → Site d → Site n
  | _, .wall => P.V.down
  | _, .bulk => id

def field (r : X → ℝ) (w : ℝ × X → ℝ) : ℝ × X → ℝ :=
  if D₀.flag then w else fixed r * w

theorem up_reg : Sm (D₀.up P) := by
  cases D₀
  · exact P.V.reg_up
  exact contDiff_id

theorem down_reg : Sm (D₀.down P) := by
  cases D₀
  · exact P.V.reg_down
  exact contDiff_id

theorem return_coord (hq : u₀ ∈ P.outer) (he : D₀.flag → r u₀.2 = 0) :
    D₀.up P (D₀.down P (coord C.p u₀)) = coord C.p u₀ := by
  cases D₀
  · have hz : fixed C.H (coord C.p u₀) = 0 := (P.factor_eq hq).trans (he rfl)
    exact (P.V.at_level hz (P.smooth _ hq.2).project).2
  rfl

theorem field_regular {w : ℝ × X → ℝ} (hr : Factor B r)
    (hw : Local (d:=d) w u₀) : Local (d:=d) (D₀.field r w) u₀ := by
  unfold field; split
  · exact hw
  exact (Local.of_reg hr.fixed_reg).mul hw

def measure (l h : ℝ) (w : ℝ × X → ℝ) (q : ℝ × X) :=
  (D₀.frame P).sample l h (localField C.p (D₀.field r w)) (coord C.p q)

end Mode

end Rays

end RobustWave
