module

public import Solution.CompactRoofs

/-! An exact finite spatial family throughout the reserved height band, with no change to the ambient domain. -/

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


structure Heights (B : Body d X) (b a : ℝ) (D : Set X) (r : X) (Q : Finset (X → ℝ)) : Prop where
  smooth : ∀ f ∈ Q, ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ f
  center : ∃ f ∈ Q, f r < -a
  localize : ∀ f ∈ Q, ∀ x ∈ B.D, f x ≤ b+a → x ∈ D
  regular : ∀ f ∈ Q, ∀ x ∈ B.D, f x ∈ Icc (-a) (b+a) →
    (∀ g ∈ Q, f x ≤ g x) → SpatialSide B f x

variable [T2Space X] [SecondCountableTopology X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Sides.heights (hb : 0 < b) (ha : 0 < a₁) (hx : r₀ ∈ B.D)
    (hs : Sides B True (Icc (-a₁) (b+a₁)) (Prod.snd ⁻¹' D) (-a₁,r₀) A₁) :
    ∃ Q, Heights B b (a₁/4) D r₀ Q := by
  classical
  obtain ⟨m,h⟩ := hits_exists (by linarith : -a₁ ≤ b+a₁) fun f hf ↦ (hs.smooth _ hf).continuous
  obtain ⟨Q,hQ,hq⟩ := h.finite hB hs (isClosed_Icc (a:=-3*a₁/4) (b:=b+a₁/2))
    (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨G,hG,hg⟩ := h.plateau hB hs (by linarith : -3*a₁/4 < -a₁/2) (by linarith)
  have hl (f) (hf : f ∈ insert G Q) (x) (hy : x ∈ B.D) : m x ≤ f x := by
    rcases Finset.mem_insert.mp hf with rfl|h'
    · exact (hg x hy).2.1
    exact ((hQ f h').2 x).1
  refine ⟨insert G Q,?_,?_,?_,?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h'
    · exact hG
    exact (hQ _ h').1
  · obtain ⟨f,hf,he⟩ := hs.center
    have hh := h.minimal _ hf _ (left_mem_Icc.mpr (by linarith)) r₀ he.le
    refine ⟨G,Finset.mem_insert_self _ _,?_⟩
    rw [(hg _ hx).2.2.1 (by linarith)]
    linarith
  · intro f hf x hy ht
    have hu := (hl _ hf x hy).trans ht
    obtain ⟨g,hg',he⟩ := h.attained x (by linarith)
    exact hs.localize g hg' (m x,x) ⟨h.interval x,hy⟩ he
  intro f hf x hy ht hm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg x hy
  have hx₁ : -3*a₁/4 < m x := by
    by_contra! hn
    linarith [h₃ hn,ht.1,hm G (Finset.mem_insert_self _ _)]
  have hx₂ := hl _ hf x hy
  obtain ⟨g,hg',he⟩ := hq x ⟨hy,show m x ∈ Icc (-3*a₁/4) (b+a₁/2)
    from ⟨hx₁.le,by linarith [ht.2]⟩⟩
  have hh := hx₂.antisymm ((hm g (Finset.mem_insert_of_mem hg')).trans_eq he.symm)
  rcases Finset.mem_insert.mp hf with rfl|hf'
  · linarith [h₄ (by linarith [ht.1]),ht.2]
  exact ((hQ f hf').2 x).2 hh

theorem stationary_heights (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F)
    (hr : (0,r₀) ∈ F) (hD : IsOpen D) (hf : Prod.snd '' F ⊆ D) :
    ∃ a > (0:ℝ), ∃ Q, Heights B b a D r₀ Q := by
  obtain ⟨a,ha,A,hA⟩ := vertical_sides hB hw hb hF hr hD hf
  exact ⟨a/4,by positivity,hA.heights hB hb ha (hF.hidden hr).2⟩

end Rays

end RobustWave
