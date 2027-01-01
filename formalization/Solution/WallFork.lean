module

public import Solution.TiltDerivative

/-! At a minimizing copy the derivative along the chosen wall direction cannot vanish. -/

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

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}


def Fork (B : Body d X) (p : X) (up : Prop) (z : Site d)
    (f g : Site d → ℝ) :=
  ∀ᶠ a in 𝓝 ((0:ℝ),z), SmAt g a.2 ∧
    (a.1 ≠ 0 → a.1*g a.2 ≤ 0 → Strong B p up (vary a.1 f g) a.2)

theorem fork_sign (hf : Sm f) (hg : SmAt (sweepWall V₀ f) z)
    (hd : fderiv ℝ (sweepWall V₀ f) z (nullV (V₀ z.2)) < 0)
    (he : e ≠ 0) (hm : e*sweepWall V₀ f z ≤ 0) :
    fderiv ℝ (vary e f (sweepWall V₀ f)) z (nullV (V₀ z.2)) ≠ 0 := by
  rw [vary_diff (hf.differentiable (by simp) _) (hg.differentiableAt (by simp))]
  intro hz
  have hp := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero he) hd
  unfold sweepWall at hm
  nlinarith only [congr_arg (e*·) hz,hm,hp]

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem regular_fork (hf : Sm f) (hx : z.2 ∈ (chartAt (Vec d) p).target)
    (hp : Pierces B p up z.2 (fderiv ℝ f z) (fderiv ℝ (fderiv ℝ f) z)) :
    Fork B p up z f 0 := by
  have hc := (hf.fderiv_right (m:=∞) (by simp))
  have he := hp.persist (A₀:=Prod.snd) (a₀:=z) hB hx continuousAt_snd
    hc.continuous.continuousAt (hc.fderiv_right (m:=∞) (by simp)).continuous.continuousAt
  filter_upwards [continuousAt_snd.eventually he,continuousAt_snd.snd.eventually
    ((chartAt (Vec d) p).open_target.eventually_mem hx)] with a ha ht
  refine ⟨contDiffAt_const,fun _ _ ↦ ?_⟩
  rw [show vary a.1 f 0 = f by ext; simp [vary]]
  exact ⟨hf.contDiffAt,ht,ha⟩

end Rays

end RobustWave
