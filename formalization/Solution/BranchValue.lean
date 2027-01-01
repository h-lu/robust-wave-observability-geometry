module

public import Solution.BranchJet

/-! The covariant curvature of a trial and the exact limit as the step tends to zero. -/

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


def paidValue (a k : Site d) (x : Vec d) (B : Body d X) (p : X)
    (q : Jet d) (G : TwoForm (Joint d)) (h c : ℝ) (w : Vec d) :=
  secondPaid a k q G h c (nullV w) - dstCov q (kick B p x w)

theorem paid_limit (B : Body d X) (p : X) (j : Joint d) (v w : Vec d)
    (q : Jet d) (G : TwoForm (Joint d)) (c : ℝ) :
    paidValue (speedAt B p j.1 v 0) (kick B p j.1.2 v) j.2.2 B p q G 0 c w =
    PairValue B p j q G c v w := by
  have he : q (c^2 • kick B p j.1.2 v,kick B p j.2.2 w) =
      -q (-(c^2 • kick B p j.1.2 v),0) + dstCov q (kick B p j.2.2 w) := by
    rw [←map_neg,show dstCov q (kick B p j.2.2 w) = q (0,kick B p j.2.2 w) by rfl,←map_add]
    simp
  simp only [paidValue,secondPaid,speedAt,zero_smul,sub_zero,mul_zero,zero_mul,PairValue,cor,
    joined,he]
  ring

theorem branch_value (hf : SmAt φ (arc B p z v t,Z))
    (hs : station (speedAt B p z v t) (fderiv ℝ φ (arc B p z v t,Z)) h t = 0)
    (c : ℝ) (w : Vec d) :
    let f := branch B p z v φ h t Z.1 c
    let j := (arc B p z v t,Z)
    TestValue B p Z.2 (fderiv ℝ f Z) (fderiv ℝ (fderiv ℝ f) Z) w =
      paidValue (speedAt B p z v t) (kick B p z.2 v) Z.2 B p
        (fderiv ℝ φ j) (fderiv ℝ (fderiv ℝ φ) j) h c w := by
  have hc := branch_pays hf h c (nullV w)
  have hh := hc.second
  rw [c2_second hc.reg,show (nullV w).1 = 1 from rfl,mul_one] at hh
  dsimp only [TestValue]
  rw [hh,branch_diff hf hs]
  rfl

def Tilts (B : Body d X) (p : X) (up : Prop) (z : Site d) (l : Cov d)
    (H : TwoForm (Site d)) :=
  Outward B p z.2 l ∧ (up → l (1,0) < 0) ∧
    ∃ v, Flex B p z.2 l v ∧ TestValue B p z.2 l H v < 0

def Slants (B : Body d X) (p : X) (up : Prop) (f : Site d → ℝ) (z : Site d) :=
  ContDiffAt ℝ 2 f z ∧ Tilts B p up z (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)

end Rays

end RobustWave
