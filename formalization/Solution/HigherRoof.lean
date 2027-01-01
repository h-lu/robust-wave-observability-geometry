module

public import Solution.RoofCut

/-! Extend each implicit spatial branch above the clipped height without creating spurious active points. -/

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


def Above (B : Body d X) (m F : X → ℝ) :=
  ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ F ∧ ∀ x, m x ≤ F x ∧ (m x=F x → SpatialSide B F x)

variable [T2Space X] [IsManifold (Iₑ d) ∞ X]

omit [MeasurableSpace X] [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem padded_smooth {χ : X → ℝ} (hχ : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ χ)
    (hf : ∀ y ∈ tsupport χ, ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ D₀ y)
    (C : ℝ) : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ (padded χ D₀ C) := by
  intro y
  by_cases h : y ∈ tsupport χ
  · have he : ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ (fun x ↦ 1-χ x) y :=
      contMDiffAt_const.sub (hχ _)
    have hd := hf _ h
    exact hd.add (((he.pow 2).mul he).mul (contMDiffAt_const.sub hd))
  refine (contMDiffAt_const (c:=C)).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
  exact padded_zero hz C

omit [T2Space X] in
theorem SpatialSide.pad (h : SpatialSide B D₀ x₀) {χ : X → ℝ}
    (hχ : ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ χ) (hx : χ x₀=1) (C : ℝ) :
    SpatialSide B (padded χ D₀ C) x₀ := by
  obtain ⟨p,hp,hh⟩ := h
  have he : (χ ∘ (chartAt (Vec d) p).symm) (chartAt _ p x₀) = 1 := by
    rwa [Function.comp_apply,(chartAt _ p).left_inv hp]
  exact ⟨p,hp,hh.pad (field_reg_at hp (hχ _)) he C⟩

theorem extend_higher (hm : ∀ x, m x < C)
    (hf : ∀ᶠ y in 𝓝 x₀, ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ D₀ y ∧
      SpatialSide B D₀ y ∧ m y ≤ D₀ y ∧ D₀ y < C) :
    ∃ F, Above B m F ∧ F =ᶠ[𝓝 x₀] D₀ := by
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=Iₑ d) x₀).mem_iff.mp hf
  refine ⟨padded χ D₀ C,⟨padded_smooth χ.contMDiff (fun _ h ↦ (hχ h).1) C,?_⟩,?_⟩
  · intro x
    by_cases hx : χ x=0
    · rw [padded_zero hx]
      exact ⟨(hm x).le,fun h ↦ ((hm x).ne h).elim⟩
    obtain ⟨_,hs,hl,hu⟩ := hχ (subset_tsupport χ hx)
    obtain ⟨ha,hb⟩ := padded_bound (χ:=χ) χ.le_one hu
    exact ⟨hl.trans ha,fun he ↦ hs.pad χ.contMDiff (hb (he.symm.trans_le hl |>.antisymm ha)) C⟩
  exact χ.eventuallyEq_one.mono fun x h ↦ padded_one h C

end Rays

end RobustWave
