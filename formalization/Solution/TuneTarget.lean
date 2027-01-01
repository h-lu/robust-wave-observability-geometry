module

public import Solution.LightDisplay
public import Solution.TangentLift

/-! One calibrated trial for each column of a massless pencil. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
variable (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p
open Select Measurement
variable (C : Pencil (d+1)) (i : ColumnIndex (d+1))


def trial (x : V) := A.calibrated x (C.tone i.1) (cycle i.2 0) (cycle i.2 1)
def idSpace (d : ℕ) := (LinearIsometry.id : Vec d →ₗᵢ[ℝ] Vec d)

variable {A C}
omit [IsManifold Iₘ ∞ X] in
theorem Point.aimed (hx : A.Point x) (C : Pencil (d+1)) {m : ℕ} (E : Vec m →ₗᵢ[ℝ] V) :
    let U := A.trial C i x
    U.display (spanDirs A.U E) (0,x,-(U.c*U.τ^2)) = Screen.trim E (Screen.model C i) := by
  apply (A.trial C i x).light x (L:=spanDirs A.U E) (D:=E) (b:=i.2) (w:=C.tone i.1) rfl rfl rfl
  exact fun j ↦ hx.aligned _ _

omit [IsManifold Iₘ ∞ X] [MeasurableSpace X] in
theorem null_freq (hC : C.N = 0) : ‖(C.tone i.1).2‖^2 = (C.tone i.1).1^2 := by
  simp only [Pencil.tone,phase,norm_smul,C.ray_unit,Real.norm_eq_abs,mul_one,sq_abs,
    neg_sq,C.dispersion,hC]
  ring

theorem Point.origin [T2Space X] (hx : A.Point x) (hC : C.N = 0) :
    let U := A.trial C i x;
    -(A.P.op (U.test 0 x).f x) = -(U.c*U.τ^2) := by
  rw [trial]
  dsimp only
  rw [hx.top,null_freq i hC];rfl

end Recovery.Compass

end RobustWave
