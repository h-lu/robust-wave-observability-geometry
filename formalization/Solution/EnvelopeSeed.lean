module

public import Solution.TrialSets

/-! An enlarged cylinder with local strict tests at every relative boundary point of a compact set. -/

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


def cylinder (B : Body d X) (I : Set ℝ) := I ×ˢ B.D

structure Seed (B : Body d X) (I : Set ℝ) (R : Set (ℝ × X))
    (y : ℝ × X) (up : Prop) (K : Set (ℝ × X)) : Prop where
  compact : IsCompact K
  inside : K ⊆ cylinder B I
  sub : K ⊆ R
  middle : y ∈ K
  edge : ∀ z ∈ K, ((cylinder B I)ᶜ ∪ K) ∈ 𝓝 z ∨ Touched B up ((cylinder B I)ᶜ ∪ K) z

theorem Touched.mono (hh : Touched B up E y₁) (hs : E ⊆ K) : Touched B up K y₁ := by
  obtain ⟨p,f,hp,hf,hh,he⟩ := hh
  exact ⟨p,f,hp,hf,hh,he.mono fun _ hz ht ↦ hs (hz ht)⟩

variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Guide.seed (hh : Guide P b I S R r y₀ up Φ) (hg : Agrees B g)
    (hI : IsCompact I) (hS : IsCompact S) (hr : r ∉ ends X b) (hy : y₀ ∈ cylinder B I)
    (ha : Persists P g b S r) :
    ∃ K, Seed B I R y₀ up K := by
  have hk := P.tiles.finite_toSet.eventually_all.mpr fun H _ ↦ H.kept_compact hB hg b
  have he := (hh.bounds hB hI hS.isClosed).and
    ((hh.projection hB hI hg).and ((hh.supports hB hI).and hk))
  obtain ⟨h,⟨hb,ho,hc,hk'⟩,⟨T,hp⟩,hh'⟩ :=
    ((he.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and (ha.plays.and self_mem_nhdsWithin)).exists
  let K := high P g b h I T Φ
  have ht := hp.sub.trans inter_subset_left
  have hs : {y | coversAt P g b h T Φ (Ioi 0) y} ⊆ (cylinder B I)ᶜ ∪ K := by
    rintro y ⟨H,hH,a,ha,t,ht,he'⟩
    by_cases hy : y ∈ cylinder B I
    · exact Or.inr ⟨hy,H,hH,a,ha,t,ht,le_of_lt he'⟩
    exact Or.inl hy
  have h₀ := hp.positive hh' hp.middle hr hh.middle.le
  refine ⟨K,hp.closed_trials hB.2.1 hI (fun H hH ↦ hk' H hH T ht hp.compact) hb,
    fun _ hy ↦ hy.1,?_,(hs h₀).resolve_left (fun hn ↦ hn hy),?_⟩
  · rintro y ⟨hy,H,hH,a,ha,t,ht,he'⟩
    exact ((hb H hH a (hp.index ha) y hy t ht).2 he').2 (hp.sub ha.1.1.1).2
  rintro y ⟨hy,H,hH,a,ha,t,ht,he'⟩
  by_cases hn : coversAt P g b h T Φ (Ioi 0) y
  · exact Or.inl (mem_of_superset (hp.positive_near hb hy hn) hs)
  have hz : H.trial Φ h a t y = 0 :=
    le_antisymm (le_of_not_gt fun h' ↦ hn ⟨H,hH,a,ha,t,ht,h'⟩) he'
  have ha' := hp.index ha
  have hl := hp.open_parameter hh' ha ht (hb H hH a ha' y hy t ht) hz
    (ho H hH a ha' y hy t ht hz) hn
  exact Or.inr ((Tile.touch hH ha hl (hc H hH a ha' y hy t ht hz) hz hn).mono hs)

end Rays

end RobustWave
