module

public import Solution.NearbyRoots

/-! Interpolation with a constant using a cubic cutoff error preserves the first two derivatives at equality. -/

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


def padded {Y : Type*} (χ F : Y → ℝ) (C : ℝ) (x : Y) :=
  F x + ((1-χ x)^2*(1-χ x))*(C-F x)

theorem padded_zero {Y : Type*} {χ F : Y → ℝ} {x : Y} (h : χ x=0) (C : ℝ) :
    padded χ F C x=C := by simp [padded,h]

theorem padded_one {Y : Type*} {χ F : Y → ℝ} {x : Y} (h : χ x=1) (C : ℝ) :
    padded χ F C x=F x := by simp [padded,h]

theorem padded_bound {Y : Type*} {χ F : Y → ℝ} {x : Y} (h : χ x ≤ 1) (hf : F x < C) :
    F x ≤ padded χ F C x ∧ (padded χ F C x = F x → χ x=1) := by
  have he := sub_nonneg.mpr h
  have hh := sub_pos.mpr hf
  refine ⟨le_add_of_nonneg_right (by positivity),fun hx ↦ h.antisymm (le_of_not_gt fun h' ↦ ?_)⟩
  have ht := sub_pos.mpr h'
  exact (lt_add_of_pos_right (F x)
    (show 0 < (1-χ x)^2*(1-χ x)*(C-F x) by positivity)).ne hx.symm

theorem padded_jet (hs : SmAt d₀ x) (hf : SmAt ρ x) (hx : d₀ x=1) (C : ℝ) (v : Vec d) :
    Along (padded d₀ ρ C) x v (fderiv ℝ ρ x v) (fderiv ℝ (fderiv ℝ ρ) x v v) := by
  have h (f : Vec d → ℝ) (h' : SmAt f x) :
      Along f x v (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x v v) :=
    ⟨h'.of_le (by simp),rfl,c2_second (h'.of_le (by simp)) _ _⟩
  have hn := (Along.const x v 1).sub (h d₀ hs)
  have hp := (hn.sq.mul hn).mul ((Along.const x v C).sub (h ρ hf))
  exact ((h ρ hf).add hp).eq (by simp [hx]) (by simp [hx])

theorem Roof.pad (h : Roof B p ρ x) (hs : SmAt d₀ x) (hx : d₀ x=1) (C : ℝ) :
    Roof B p (padded d₀ ρ C) x := by
  have he : fderiv ℝ (padded d₀ ρ C) x = fderiv ℝ ρ x :=
    ContinuousLinearMap.ext fun v ↦ (padded_jet hs h.1 hx C v).first
  have hn : SmAt (fun y ↦ 1-d₀ y) x := contDiffAt_const.sub hs
  have hp : SmAt (padded d₀ ρ C) x :=
    h.1.add (((hn.pow 2).mul hn).mul (contDiffAt_const.sub h.1))
  obtain ⟨hr,v,hu,he',hv,hh,hw⟩ := h
  refine ⟨hp,?_⟩
  rw [he]
  refine ⟨v,hu,he',hv,?_,hw⟩
  have ht := (padded_jet hs hr hx C v).second
  rw [c2_second (hp.of_le (by simp))] at ht
  rwa [spaceHess,he,ht]

end Rays

end RobustWave
