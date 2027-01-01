module

public import Solution.BranchValue

/-! Continuous dependence of the arc test, including velocities, at step zero. -/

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

variable {Y₀ : Type*} [TopologicalSpace Y₀] {i₀ : Y₀}
  {π₀ : Y₀ → Jet d} {π₁ : Y₀ → TwoForm (Joint d)} {π₂ : Y₀ → Joint d}
  {h₀ t₁ : Y₀ → ℝ} {v₀ w₀ : Y₀ → Vec d}


def CanCharge (B : Body d X) (p : X) (up : Prop) (j : Joint d) (v : Vec d) (h t : ℝ)
    (q : Jet d) (G : TwoForm (Joint d)) :=
  station (speedAt B p j.1 v t) q h t = 0 →
    Outward B p j.2.2 (dstCov q) ∧ (up → dstCov q (1,0) < 0) ∧
    ∃ w c, Flex B p j.2.2 (dstCov q) w ∧
      paidValue (speedAt B p j.1 v t) (kick B p j.1.2 v) j.2.2 B p q G h c w < 0

theorem CanCharge.slant (hf : SmAt φ (arc B p j.1 v t,j.2))
    (hh : CanCharge B p up j v h t (fderiv ℝ φ (arc B p j.1 v t,j.2))
        (fderiv ℝ (fderiv ℝ φ) (arc B p j.1 v t,j.2)))
    (hm : IsLocalMin (charge B p j.1 v φ h id (fun _ ↦ j.2)) t) :
    ∃ c, Slants B p up (branch B p j.1 v φ h t j.2.1 c) j.2 := by
  have hs := station_of_min hf hm
  obtain ⟨ho,hr,w,c,hw,hp⟩ := hh hs
  refine ⟨c,(branch_pays hf h c 0).reg,?_,?_,w,?_,?_⟩
  · rwa [branch_diff hf hs]
  · rwa [branch_diff hf hs]
  · rwa [branch_diff hf hs]
  · exact (branch_value hf hs c w).trans_lt hp

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem paid_cont (hj : ContinuousAt π₂ i₀)
    (hx : (π₂ i₀).1.2 ∈ (chartAt (Vec d) p).target)
    (hy : (π₂ i₀).2.2 ∈ (chartAt (Vec d) p).target)
    (hv : ContinuousAt v₀ i₀) (hw : ContinuousAt w₀ i₀)
    (hh : ContinuousAt h₀ i₀) (ht : ContinuousAt t₁ i₀)
    (hq : ContinuousAt π₀ i₀) (hg : ContinuousAt π₁ i₀) (c : ℝ) :
    ContinuousAt (fun a ↦ paidValue (speedAt B p (π₂ a).1 (v₀ a) (t₁ a))
      (kick B p (π₂ a).1.2 (v₀ a)) (π₂ a).2.2 B p (π₀ a) (π₁ a) (h₀ a) c (w₀ a)) i₀ := by
  have ha := hB.gamma_cont hj.fst.snd hx hv hv
  have hb := hB.gamma_cont hj.snd.snd hy hw hw
  have hc := dst_cont hq
  unfold paidValue secondPaid speedAt kick nullV
  fun_prop

end Rays

end RobustWave
