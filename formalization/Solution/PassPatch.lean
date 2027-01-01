module

public import Solution.PairCost

/-! Read both derivatives and the output time derivative of a comparison at a chart contact. -/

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


def endRate (p : X) (Φ : (ℝ × X) × (ℝ × X) → ℝ) (i : (ℝ × X) × (ℝ × X)) :=
  dstCov (fderiv ℝ (Φ ∘ decodePair (d:=d) p) (coordPair p i)) (1,0)

structure GoodPair (B : Body d X) (p : X) (Φ : (ℝ × X) × (ℝ × X) → ℝ)
    (i : (ℝ × X) × (ℝ × X)) (t : ℝ) : Prop where
  left : i.1.2 ∈ (chartAt (Vec d) p).source
  right : i.2.2 ∈ (chartAt (Vec d) p).source
  smooth : SmAt (Φ ∘ decodePair (d:=d) p) (coordPair p i)
  passes : Passes B p Φ i
  rate : endRate (d:=d) p Φ i = t

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Flight.ValidPair.rate (h : A.ValidPair (spatial d j))
    (ht : SmAt τ (temporal d j)) (hm : Raises B m) (e : ℝ) :
    dstCov (fderiv ℝ (adjusted A τ m e) j) (1,0) = fderiv ℝ τ (temporal d j) (0,1) := by
  have hx := h.close.sources.1
  have hy := h.close.sources.2
  have hs := h.close.reg hB
  have hh := vary_diff ((together_reg hs ht).differentiableAt (by simp))
    ((hm.smooth hx hy).differentiableAt (by simp)) e ((0,(1,0)) : Joint d)
  change fderiv ℝ (vary e _ _) j (0,(1,0)) = _
  rw [hh,hm.df hx hy]
  have hd : fderiv ℝ (Rays.together A.action τ) j (0,(1,0)) = _ := together_dst hs ht (1,0)
  rw [hd]
  simp
  exact map_zero _

theorem PatchAt.good (h : PatchAt A L₀ (positions i)) (hd : positions i ∈ B.D ×ˢ B.D)
    (ht : SmAt τ (times i)) (hm : Raises B m) (he : 0 < e)
    (hp : srcCov (fderiv ℝ (adjusted A τ m e) (coordPair p i)) ≠ 0 ∧
      Links B p (coordPair p i) (fderiv ℝ (adjusted A τ m e) (coordPair p i))
        (fderiv ℝ (fderiv ℝ (adjusted A τ m e)) (coordPair p i))) :
    GoodPair B p (pairCost L₀ τ m e) i (fderiv ℝ τ (times i) (0,1)) := by
  let j := coordPair (d:=d) p i
  have hc := h.localize τ m e
  have hv : A.ValidPair (spatial d j) := h.2.2.2.1
  have hs := hv.signs hB (h.2.2.2.2 hd) ht hm he
  have hh := (hv.adjusted_reg hB ht hm e).congr_of_eventuallyEq hc
  refine ⟨h.1,h.2.1,hh,⟨hh.of_le (by simp),?_⟩,?_⟩
  · rw [hc.fderiv_eq,(hc.fderiv (𝕜:=ℝ)).fderiv_eq]
    exact ⟨hv.close.sources.1,hv.close.sources.2,hp.1,hs.1,hs.2,hp.2⟩
  unfold endRate
  rw [hc.fderiv_eq]
  exact hv.rate hB ht hm e

end Rays

end RobustWave
