module

public import Solution.TrialBounds

/-! The comparison improves at the normal projection of an unprojected input, uniformly in the output. -/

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


abbrev Extra (d : ℕ) := ℝ × Site d
def shuffle (d : ℕ) : Extra d × Vec d →L[ℝ] Joint d :=
  let a := ContinuousLinearMap.fst ℝ (Extra d) (Vec d)
  let b := ContinuousLinearMap.snd ℝ (Extra d) (Vec d)
  let t := ContinuousLinearMap.fst ℝ ℝ (Site d)
  let u := ContinuousLinearMap.snd ℝ ℝ (Site d)
  ((t.comp a).prod b).prod (u.comp a)

def projectInput (B : Body d X) (g : X → X × ℝ) (i : (ℝ × X) × (ℝ × X)) :=
  ((i.1.1,project B g i.1.2),i.2)

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem GoodPair.order (hg : Agrees B g) (hh : GoodPair B p Φ i t)
    (hd : i.1.2 ∈ B.D) :
    ∀ᶠ u in 𝓝 i, Φ (projectInput B g u) ≤ Φ u := by
  let c := chartAt (Vec d) p
  let f := Φ ∘ decodePair (d:=d) p
  let k := fun u : (ℝ × X) × (ℝ × X) ↦ ((u.1.1,coord (d:=d) p u.2),c u.1.2)
  have hc : ContinuousAt k i :=
    (continuousAt_fst.fst.prodMk_nhds ((coord_regular hh.right).continuousAt.comp
      continuousAt_snd)).prodMk_nhds
        ((c.continuousAt hh.left).tendsto.comp continuousAt_fst.snd.tendsto)
  have hx := c.map_source hh.left
  have hm : c.symm (c i.1.2) ∈ B.D := by rwa [c.left_inv hh.left]
  have hf : SmAt f (shuffle d (k i)) := hh.smooth
  have hl := hf.comp (k i) (shuffle d).contDiff.contDiffAt
  have hs : ∀ᶠ z in 𝓝 (k i),
      (f ∘ shuffle d) (z.1,coordProj B g p z.2) ≤ (f ∘ shuffle d) z := by
    refine hg.order hB hx hm (hl.of_le (by simp)) ?_
    intro h
    obtain ⟨ρ,hρ,hn⟩ := hh.passes.2.front h
    refine ⟨ρ,hρ,?_⟩
    rw [fderiv_comp _ (hf.differentiableAt (by simp)) (shuffle d).differentiableAt,
      (shuffle d).fderiv]
    exact hn
  have hp : Tendsto (project B g) (𝓝 i.1.2) (𝓝 i.1.2) := by
    simpa only [project_mem g hd] using (hg.reg hB hd).self_of_nhds.1.tendsto
  have he (u : (ℝ × X) × (ℝ × X)) (h₁ : u.1.2 ∈ c.source) (h₂ : u.2.2 ∈ c.source) :
      f (shuffle d (k u)) = Φ u := by
    change Φ (decode p (coord (d:=d) p u.1),decode p (coord (d:=d) p u.2)) = _
    rw [decode_coord h₁,decode_coord h₂]
  have hu := c.open_source.eventually_mem hh.left
  filter_upwards [hc.eventually hs,continuousAt_fst.snd.eventually hu,
    continuousAt_snd.snd.eventually (c.open_source.eventually_mem hh.right),
    continuousAt_fst.snd.eventually (hp.eventually hu)] with u hu' h₁ h₂ h₃
  rw [←he (projectInput B g u) h₃ h₂,←he u h₁ h₂]
  change f (shuffle d ((k u).1,c (project B g (c.symm (c u.1.2))))) ≤ _ at hu'
  rw [c.left_inv h₁] at hu'
  exact hu'

end Rays

end RobustWave
