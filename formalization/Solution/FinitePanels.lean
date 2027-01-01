module

public import Solution.PanelCopies

/-! A finite family of globally smooth sides on the whole compact output cylinder. -/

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


structure Sides (B : Body d X) (up : Prop) (I : Set ℝ) (R : Set (ℝ × X))
    (r : ℝ × X) (A : Finset (ℝ × X → ℝ)) : Prop where
  smooth : ∀ f ∈ A, Reg d f
  center : Below A r
  localize : ∀ f ∈ A, ∀ y ∈ cylinder B I, f y ≤ 0 → y ∈ R
  regular : ∀ f ∈ A, ∀ y ∈ cylinder B I, f y = 0 → (∀ g ∈ A, 0 ≤ g y) → SharpSide B up f y

theorem Panels.join [DecidableEq (ℝ × X → ℝ)] (h₁ : Panels B up C₀ R K A₁)
    (h₂ : Panels B up C₀ R K A₂) : Panels B up C₀ R K (A₁ ∪ A₂) := by
  intro f hf
  rcases Finset.mem_union.mp hf with ha|ha
  · refine ⟨(h₁ f ha).1,fun y hy hh ↦ ?_⟩
    obtain ⟨hr,he⟩ := (h₁ f ha).2 y hy hh
    exact ⟨hr,fun hk hm ↦ he hk fun g hg ↦ hm g (Finset.mem_union_left _ hg)⟩
  refine ⟨(h₂ f ha).1,fun y hy hh ↦ ?_⟩
  obtain ⟨hr,he⟩ := (h₂ f ha).2 y hy hh
  exact ⟨hr,fun hk hm ↦ he hk fun g hg ↦ hm g (Finset.mem_union_right _ hg)⟩

theorem Panels.sides (h : Panels B up (cylinder B I) R K A₁)
    (hr : r ∈ K) (hh : ∀ y ∈ K, Below A₁ y) : Sides B up I R r A₁ := by
  refine ⟨fun _ hf ↦ (h _ hf).1,hh _ hr,fun _ hf _ hy hs ↦ ((h _ hf).2 _ hy hs).1,?_⟩
  intro f hf y hy he hm
  refine ((h f hf).2 _ hy he.le).2 ?_ fun g hg ↦ he.trans_le (hm g hg)
  intro hk
  obtain ⟨g,hg,hn⟩ := hh y hk
  exact hn.not_ge (hm g hg)

variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Seed.panels (hw : WeakWall B) (hk : Seed B I R y₀ up K)
    (hI : IsCompact I) (hR : IsOpen R) :
    ∃ A, Sides B up I R y₀ A := by
  classical
  have hc : IsCompact (cylinder B I) := hI.prod hB.2.1
  suffices ∃ A, Panels B up (cylinder B I) R K A ∧ ∀ y ∈ K, Below A y by
    obtain ⟨A,hA,he⟩ := this
    exact ⟨A,hA.sides hk.middle he⟩
  apply hk.compact.induction_on (p:=fun U ↦
    ∃ A, Panels B up (cylinder B I) R K A ∧ ∀ y ∈ U, Below A y)
  · exact ⟨∅,by simp [Panels],fun _ h ↦ h.elim⟩
  · rintro _ _ h ⟨A,ha,hh⟩
    exact ⟨A,ha,fun _ hy ↦ hh _ (h hy)⟩
  · rintro _ _ ⟨A,ha,hh⟩ ⟨A',ha',hh'⟩
    refine ⟨_,ha.join ha',?_⟩
    rintro y (hy|hy)
    · obtain ⟨f,hf,h⟩ := hh _ hy
      exact ⟨f,Finset.mem_union_left _ hf,h⟩
    obtain ⟨f,hf,h⟩ := hh' _ hy
    exact ⟨f,Finset.mem_union_right _ hf,h⟩
  intro y hy
  obtain ⟨F,G,hg⟩ := hk.pair hB hw hR hy
  obtain ⟨A,ha,f,hf,hn⟩ := hg.panels hc hR
  refine ⟨{x | f x < 0},mem_nhdsWithin_of_mem_nhds ?_,A,ha,fun _ h ↦ ⟨f,hf,h⟩⟩
  exact (ha _ hf).1.continuous.continuousAt.eventually (gt_mem_nhds hn)

end Rays

end RobustWave
