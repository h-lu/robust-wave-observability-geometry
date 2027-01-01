module

public import Solution.GridControl

/-! The perturbed comparison and its germ in the common chart. -/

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


def positions (i : (ℝ × X) × (ℝ × X)) := (i.1.2,i.2.2)
def times (i : (ℝ × X) × (ℝ × X)) := (i.1.1,i.2.1)

def pairCost (L : X × X → ℝ) (τ : TimeCost) (m : X → ℝ) (e : ℝ)
    (i : (ℝ × X) × (ℝ × X)) :=
  L (positions i) + τ (times i) + e * (m i.1.2 + m i.2.2)

omit [ChartedSpace (Vec d) X] [MeasurableSpace X] in
theorem positions_cont : Continuous (positions (X:=X)) :=
  continuous_fst.snd.prodMk continuous_snd.snd

omit [ChartedSpace (Vec d) X] [MeasurableSpace X] in
theorem times_cont : Continuous (times (X:=X)) :=
  continuous_fst.fst.prodMk continuous_snd.fst

theorem pairCost_cont (h : ContinuousAt L₀ (positions i))
    (ht : ContinuousAt τ (times i)) (hm : Raises B m) :
    ContinuousAt (fun a ↦ pairCost L₀ τ m a.1 a.2) (e,i) := by
  have hc := hm.regular.continuous
  have hh : ContinuousAt (fun v ↦ L₀ (positions v) + τ (times v)) i :=
    (h.comp positions_cont.continuousAt).add (ht.comp times_cont.continuousAt)
  exact (hh.comp (continuousAt_snd (p:=(e,i)))).add
    (continuousAt_fst.mul ((hc.continuousAt.comp continuousAt_snd.fst.snd).add
      (hc.continuousAt.comp continuousAt_snd.snd.snd)))

variable [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] in
theorem coordPair_cont (hx : i.1.2 ∈ (chartAt (Vec d) p).source)
    (hy : i.2.2 ∈ (chartAt (Vec d) p).source) : ContinuousAt (coordPair (d:=d) p) i :=
  ((coord_regular hx).continuousAt.comp continuousAt_fst).prodMk_nhds
    ((coord_regular hy).continuousAt.comp continuousAt_snd)

omit [IsManifold (Iₑ d) ∞ X] in
theorem PatchAt.localize (h : PatchAt A L₀ (positions i)) (τ : TimeCost) (m : X → ℝ) (e : ℝ) :
    pairCost L₀ τ m e ∘ decodePair p =ᶠ[𝓝 (coordPair p i)] adjusted A τ m e := by
  let c := chartAt (Vec d) p
  let j := coordPair (d:=d) p i
  have hx : j.1.2 ∈ c.target := c.map_source h.1
  have hy : j.2.2 ∈ c.target := c.map_source h.2.1
  have hd : Tendsto (fun a : Joint d ↦ (c.symm a.1.2,c.symm a.2.2)) (𝓝 j) (𝓝 (positions i)) := by
    have hh : (c.symm j.1.2,c.symm j.2.2) = positions i :=
      Prod.ext (c.left_inv h.1) (c.left_inv h.2.1)
    rw [←hh]
    exact (((c.symm.continuousAt hx).comp continuousAt_snd).comp continuousAt_fst).prodMk_nhds
      (((c.symm.continuousAt hy).comp continuousAt_snd).comp continuousAt_snd)
  filter_upwards [hd.eventually h.2.2.1,continuousAt_fst.eventually (target_near (z:=j.1) hx),
    continuousAt_snd.eventually (target_near (z:=j.2) hy)] with a ha h₁ h₂
  change L₀ (c.symm a.1.2,c.symm a.2.2) + τ (temporal d a) + e * wallPair p m a =
    A.action (a.1.2,a.2.2) + τ (temporal d a) + e * wallPair p m a
  change L₀ _ = A.action (c (c.symm a.1.2),c (c.symm a.2.2)) at ha
  rw [ha,c.right_inv h₁,c.right_inv h₂]

end Rays

end RobustWave
