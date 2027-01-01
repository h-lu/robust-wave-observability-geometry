module

public import Solution.HigherRoof

/-! A local finite collection of extended hitting times realizes the clipped height throughout each interior patch. -/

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


omit [MeasurableSpace X] in
theorem Hits.touch (h : Hits A₁ lo hi m) (hx : m x₀ ∈ Ioo lo hi) :
    ∃ f ∈ A₁, f (m x₀,x₀)=0 := by
  obtain ⟨f,hf,he⟩ := h.attained x₀ hx.2
  exact ⟨f,hf,he.antisymm (h.nonneg hx.1 hf)⟩

variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Hits.root (h : Hits A₁ lo hi m) (hs : Sides B True (Icc lo hi) R r A₁)
    (hx : x₀ ∈ B.D) (hi' : m x₀ ∈ Ioo lo hi) (hf : F₁ ∈ A₁) :
    ∃ G, Above B m G ∧ ∀ᶠ y in 𝓝 x₀, F₁ (m y,y)=0 → m y=G y := by
  have ht : ContinuousAt (fun y ↦ (m y,y)) x₀ :=
    (h.contAt hs hx).prodMk_nhds continuousAt_id
  have hb : ∀ x, m x < hi+1 := fun x ↦ (h.interval x).2.trans_lt (by linarith)
  by_cases he : F₁ (m x₀,x₀)=0
  · have hu := hs.regular _ hf (m x₀,x₀) ⟨h.interval _,hx⟩ he
      (fun _ hg ↦ h.nonneg hi'.1 hg)
    obtain ⟨ϕ,hϕ,hg,hn⟩ := hu.roots hB (hs.smooth _ hf) he
    have ha : ϕ x₀ ∈ Ioo lo hi := by rwa [hϕ]
    have hd : ∀ᶠ y in 𝓝 x₀, ContMDiffAt (Iₑ d) 𝓘(ℝ,ℝ) ∞ ϕ y ∧
        SpatialSide B ϕ y ∧ m y ≤ ϕ y ∧ ϕ y < hi+1 := by
      filter_upwards [hg,hg.self_of_nhds.1.continuousAt.eventually
        (isOpen_Ioo.eventually_mem ha)] with y hy hy'
      exact ⟨hy.1,hy.2.1,h.minimal _ hf _ (Ioo_subset_Icc_self hy') _ hy.2.2.le,
        hy'.2.trans (by linarith)⟩
    obtain ⟨G,hG,heq⟩ := extend_higher hb hd
    refine ⟨G,hG,?_⟩
    filter_upwards [heq,ht.eventually hn] with y hy hy'
    exact fun hh ↦ (hy.trans (hy' hh)).symm
  refine ⟨fun _ ↦ hi+1,⟨contMDiff_const,fun x ↦ ⟨(hb x).le,fun hh ↦ ((hb x).ne hh).elim⟩⟩,?_⟩
  filter_upwards [((h.cont _ hf).continuousAt.comp ht).eventually (isOpen_ne.mem_nhds he)]
    with y hy
  exact fun hh ↦ (hy hh).elim

theorem Hits.patch (h : Hits A₁ lo hi m) (hs : Sides B True (Icc lo hi) R r A₁)
    (hx : x₀ ∈ B.D) (hi' : m x₀ ∈ Ioo lo hi) :
    ∃ Q : Finset (X → ℝ), (∀ g ∈ Q, Above B m g) ∧ ∀ᶠ y in 𝓝 x₀, ∃ g ∈ Q, m y=g y := by
  classical
  choose G hG hg using (fun f : A₁ ↦ h.root hB hs hx hi' f.property)
  refine ⟨A₁.attach.image G,?_,?_⟩
  · intro g ha
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
    exact hG f
  filter_upwards [(h.contAt hs hx).eventually (isOpen_Ioo.eventually_mem hi'),
    eventually_all.mpr hg] with y hy hh
  obtain ⟨f,hf,he⟩ := h.touch hy
  exact ⟨G ⟨f,hf⟩,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hh ⟨f,hf⟩ he⟩

end Rays

end RobustWave
