module

public import Solution.RootJet

/-! A first time root inherits strict transverse spatial curvature from the active spacetime branch. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


def Roof (B : Body d X) (p : X) (ρ : Vec d → ℝ) (x : Vec d) :=
  SmAt ρ x ∧ ∃ v, gForm B p x v v=1 ∧ fderiv ℝ ρ x v=1 ∧
    (∃ u, gForm B p x v u=0 ∧ fderiv ℝ ρ x u ≠ 0) ∧ spaceHess B p x ρ v v < 0 ∧
    ((chartAt (Vec d) p).symm x ∈ frontier B.D →
      ∃ ψ, Boundary B p ψ x ∧ 0 < fderiv ℝ ρ x (unitOut B p ψ x) ∧ fderiv ℝ ψ x v ≠ 0)

def SpatialSide (B : Body d X) (F : X → ℝ) (y : X) :=
  ∃ p, y ∈ (chartAt (Vec d) p).source ∧ Roof B p (F ∘ (chartAt (Vec d) p).symm) (chartAt _ p y)

theorem TimeRoot.roof (h : TimeRoot f t x ρ) (hf : Strong B p True f (t,x)) :
    Roof B p ρ x := by
  obtain ⟨hs,_,ht,v,⟨⟨⟨hu,hv⟩,w,hw,hn⟩,hg⟩,hc⟩ := hf
  have hp := ht trivial
  have hq : fderiv ℝ ρ x v=1 := by
    rw [show ((1:ℝ),v)=(1,0) + ((0:ℝ),v) by simp,map_add,h.diff hs] at hv
    apply mul_left_cancel₀ hp.ne
    linarith
  have he := h.valueAt hs hq B p
  rw [he] at hg
  rw [h.diff hs] at hn
  refine ⟨h.regular.self_of_nhds.1,v,hu,hq,⟨w,hw,right_ne_zero_of_mul hn⟩,
    neg_of_mul_neg_right hg (neg_pos.mpr hp).le,?_⟩
  intro hx
  obtain ⟨ψ,hψ,hl,hh⟩ := hc hx
  rw [h.diff hs] at hl
  exact ⟨ψ,hψ,pos_of_mul_pos_right hl (neg_pos.mpr hp).le,hh⟩

theorem Roof.congr (h : Roof B p ρ x) (he : d₀ =ᶠ[𝓝 x] ρ) : Roof B p d₀ x := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  simp only [spaceHess,he.fderiv_eq,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
  exact h.2

end Rays

end RobustWave
