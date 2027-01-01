module

public import Solution.ChartEquation
public import Solution.StrongLift

/-! Elliptic gain up to arbitrary order on the original smooth body. Each extra application of the Dirichlet resolvent gives two more local derivatives, continuously in the original L² input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X] [MeasurableSpace X]
    {B : Body (m+1) X} [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {C : Piece B} {hB : Admissible B}
    {x : X} {y : Vec (m+1)}
open WallSobolev


theorem LocalOrder.weaken {U : H₀ hB n} (h : LocalOrder k U) (hl : l ≤ k) :
    LocalOrder l U := fun C i ↦ (h C i).weaken hl

theorem LocalOrder.gain {U : H₀ hB n} (h : LocalOrder k U) :
    LocalOrder (k+2) ((H₀.value hB n).adjoint (H₀.value hB n U)) := by
  induction k with
  | zero => exact local_base hB _
  | succ k ih =>
    let W := (H₀.value hB n).adjoint (H₀.value hB n U)
    have hw := ih (h.weaken (Nat.le_succ _))
    intro C i
    obtain ⟨S⟩ := C.plateau
    obtain ⟨R,hr⟩ := S.thin
    obtain ⟨a,ha,he⟩ := C.medium hB
    have h₁ := R.source_order hB (h C i)
    have h₂ := (R.cost_lower hB).1 (k+1) _ (hw S.wide i)
    exact bootstrap ha C.compact (C.zoom_held i W) (h₁.add h₂.neg)
      (R.equation S hr ha he i U)

namespace Dirichlet

local notation "L" => Lp (Vec n) 2 B.vol

def resolve (hB : Admissible B) (n : ℕ) (p : ℕ) : Lp (Vec n) 2 B.vol →L[ℝ] H₀ hB n :=
  Nat.rec (motive:=fun _ ↦ Lp (Vec n) 2 B.vol →L[ℝ] H₀ hB n) (H₀.value hB n).adjoint
    (fun _ R ↦ (H₀.value hB n).adjoint.comp ((H₀.value hB n).comp R)) p

theorem resolve_zero (F : L) : resolve hB n 0 F = (H₀.value hB n).adjoint F := rfl

theorem resolve_step (p : ℕ) (F : L) : resolve hB n (p+1) F =
    (H₀.value hB n).adjoint (H₀.value hB n (resolve hB n p F)) := rfl

theorem resolve_order (p : ℕ) (F : L) :
    LocalOrder (2*p+2) (resolve hB n p F) := by
  induction p with
  | zero => rw [resolve_zero,Nat.mul_zero]; exact local_base hB F
  | succ p ih =>
    rw [resolve_step,Nat.mul_succ]
    exact ih.gain

theorem chart_resolvent (hB : Admissible B) (p : ℕ) (C : Piece B) (i : Fin n) :
    ∃ A : L →L[ℝ] Hs (2*p+2), ∀ F, Wkp.value (2*p+2) (A F) =
      value₁ (C.zoom hB i (resolve hB n p F)).val :=
  smooth_lift ((C.zoom hB i).comp (resolve hB n p)) fun F ↦ resolve_order p F C i

end Dirichlet

end RobustWave
