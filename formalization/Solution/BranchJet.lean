module

public import Solution.ChargeJet

/-! A single trial at an interior critical parameter represents a smooth upper test for the cost. -/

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
variable {z : Site d} {j : Joint d} {l : Cov d} {q : Jet d}
  {a : Data d} {ρ : Vec d → ℝ} {b C : ℝ} {S F : Set (ℝ × X)}
  {U V : Set (Site d)} {H : TwoForm (Site d)} {G : TwoForm (Joint d)}

variable {r : ℝ × X} {g : X → X × ℝ} {M : ℝ → Set ((ℝ × X) × (ℝ × X) × ℝ × X)}
    {K L R T : Set (ℝ × X)}
open WallChart

variable {Φ : (ℝ × X) × (ℝ × X) → ℝ} {i : (ℝ × X) × (ℝ × X)}
    {φ : Joint d → ℝ}

open Profile
variable {τ : TimeCost} {A : Flight B p x} {e θ : ℝ} {m : X → ℝ} {L₀ : X × X → ℝ}
    {J₀ : Joint d → ℝ} {P : Grid B} {η : ℝ}

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}
variable {up : Prop} {y₀ : ℝ × X} {t₀ : ℝ}
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {σ : E₀ → ℝ} {Y : E₀ → Site d} {z₀ w₀ : E₀}
  {Z W : Site d} {c : ℝ}


def slide (s t c : ℝ) (z : Site d) := t + c * (z.1 - s)

theorem slide_along (s t c : ℝ) (z u : Site d) :
    Along (slide s t c) z u (c*u.1) 0 := by
  have h := Along.linear (ContinuousLinearMap.fst ℝ ℝ (Vec d)) z u
  exact ((Along.const z u t).add ((h.sub (Along.const z u s)).const_mul c)).eq
    (by simp) (by simp)

def branch (B : Body d X) (p : X) (z : Site d) (v : Vec d)
    (φ : Joint d → ℝ) (h t s c : ℝ) :=
  charge B p z v φ h (slide s t c) id

theorem branch_pays (hf : SmAt φ (arc B p z v t,Z)) (h c : ℝ) (u : Site d) :
    let j := (arc B p z v t,Z)
    let q := fderiv ℝ φ j
    let G := fderiv ℝ (fderiv ℝ φ) j
    let a := speedAt B p z v t
    Along (branch B p z v φ h t Z.1 c) Z u (firstPaid a q h t (c*u.1) u)
      (secondPaid a (kick B p z.2 v) q G h (c*u.1) u) := by
  have hf' : SmAt φ (alongArc B p z v (slide Z.1 t c) id Z) := by
    simpa [alongArc,slide] using hf
  have hh := charge_along z v hf' (slide_along Z.1 t c Z u) contDiffAt_id (by simp) h
  simpa [alongArc,branch,slide] using hh

theorem branch_diff (hf : SmAt φ (arc B p z v t,Z))
    (hs : station (speedAt B p z v t) (fderiv ℝ φ (arc B p z v t,Z)) h t = 0) (c : ℝ) :
    fderiv ℝ (branch B p z v φ h t Z.1 c) Z = dstCov (fderiv ℝ φ (arc B p z v t,Z)) := by
  apply ContinuousLinearMap.ext
  intro u
  rw [(branch_pays hf h c u).first,firstPaid]
  let a := speedAt B p z v t
  have he : ((c*u.1) • a,u) = (c*u.1) • (a,(0:Site d)) + (0,u) := by simp
  rw [he,map_add,map_smul,smul_eq_mul]
  unfold station at hs
  change _ = fderiv ℝ φ (arc B p z v t,Z) (0,u)
  linear_combination c*u.1 * hs

end Rays

end RobustWave
