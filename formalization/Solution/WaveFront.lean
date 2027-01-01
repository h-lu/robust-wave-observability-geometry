module

public import Solution.SignedRoof

/-! A common description of the moving and stationary envelopes on an enlarged slab. -/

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


structure Front (B : Body d X) (b : ℝ) (R : Set (ℝ × X)) (r : X) (fixed : Prop) where
  top : ℝ
  longer : b < top
  pad : ℝ
  pos : 0 < pad
  faces : Finset (ℝ × X → ℝ)
  smooth : ∀ f ∈ faces, Reg d f
  depth : ℝ × X → ℝ
  cont : Continuous depth
  inside : ℝ × X → ℝ
  cin : Continuous inside
  steady : fixed → ∀ t x, inside (t,x) = inside (0,x)
  start : pad < inside (0,r)
  major : ∀ z, inside z ≤ depth z
  bound : ∀ f ∈ faces, ∀ z, -f z ≤ depth z
  attains : ∀ z, ∃ f ∈ faces, -f z = depth z
  confine : ∀ z ∈ cylinder B (J top), 0 ≤ depth z → z ∈ R
  sharp : ∀ f ∈ faces, ∀ z ∈ cylinder B (J top), 0 ≤ depth z → inside z ≤ pad →
    -f z = depth z → SharpSide B False f z

def highest {Y : Type*} {A : Finset (Y → ℝ)} (h : A.Nonempty) (y : Y) :=
  A.sup' h fun f ↦ -f y

section
variable {Y : Type*} {A' : Finset (Y → ℝ)} (h₀ : A'.Nonempty)

theorem highest_ge {f : Y → ℝ} (hf : f ∈ A') (y : Y) :
    -f y ≤ highest h₀ y := Finset.le_sup' (fun g ↦ -g y) hf

theorem highest_at (y : Y) : ∃ f ∈ A', -f y = highest h₀ y := by
  obtain ⟨f,hf,he⟩ := Finset.exists_mem_eq_sup' h₀ fun g ↦ -g y
  exact ⟨f,hf,he.symm⟩

theorem highest_cont [TopologicalSpace Y] (hc : ∀ f ∈ A', Continuous f) :
    Continuous (highest h₀) :=
  Continuous.finset_sup'_apply (f:=fun f y ↦ -f y) h₀ fun f hf ↦ (hc f hf).neg
end

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem SharpSide.near (hs : SharpSide B up F₁ r) (hf : Reg d F₁) :
    ∀ᶠ y in 𝓝 r, SharpSide B up F₁ y := by
  obtain ⟨p,hx,hp⟩ := hs
  have hh := hp.near hB ((target_near hp.2.1).mono fun _ hy ↦ local_regular hy (hf _))
  filter_upwards [((coord_regular (z:=r) hx).continuousAt.eventually hh),
    continuousAt_snd.eventually ((chartAt (Vec d) p).open_source.eventually_mem hx)]
    with y hy hs
  exact ⟨p,hs,hy⟩

theorem Sides.band (hs : Sides B False (J t) R (0,r₀) A₁) (h : A₁.Nonempty) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ f ∈ A₁, ∀ z ∈ cylinder B (J t),
      0 ≤ highest h z → highest h z ≤ e → -f z = highest h z → SharpSide B False f z := by
  apply A₁.finite_toSet.eventually_all.mpr
  intro f hf
  apply uniform (isCompact_Icc.prod hB.2.1)
  intro μ hμ y z hz _ ht
  have hu := (highest_cont h fun g hg ↦ (hs.smooth g hg).continuous).continuousAt.tendsto.comp ht
  have hv := ((hs.smooth f hf).continuous.neg).continuousAt.tendsto.comp ht
  have he : Tendsto id μ (𝓝 (0:ℝ)) := hμ
  rcases μ.em (fun i ↦ 0 ≤ highest h (y i) ∧ highest h (y i) ≤ i ∧ -f (y i)=highest h (y i))
    with hp|hp
  · have hh : highest h z = 0 := le_antisymm
      (le_of_tendsto_of_tendsto hu he (hp.mono fun i hi ↦ hi.2.1))
      (ge_of_tendsto hu (hp.mono fun i hi ↦ hi.1))
    have hq : -f z = highest h z := tendsto_nhds_unique hv
      (hu.congr' (hp.mono fun i hi ↦ hi.2.2.symm))
    have hc := hs.regular f hf z hz (by linarith) fun g hg ↦ by
      linarith [highest_ge h hg z]
    exact (ht.eventually (hc.near hB (hs.smooth f hf))).mono fun i hi _ _ _ ↦ hi
  exact hp.mono fun i hi h₁ h₂ h₃ ↦ (hi ⟨h₁,h₂,h₃⟩).elim


variable [T2Space X] [SecondCountableTopology X]

theorem moving_front (hw : WeakWall B) (hb : 0 < b) (hF : Stays B b F)
    (hr : (0,r₀) ∈ F) (hR : IsOpen R) (hf : F ⊆ R) :
    Nonempty (Front B b R r₀ False) := by
  obtain ⟨t,ht,A,hs⟩ := moving_sides hB hw hb hF hr hR hf
  obtain ⟨f,hf,hz⟩ := hs.center
  have hn : A.Nonempty := ⟨f,hf⟩
  have hp : 0 < highest hn (0,r₀) := lt_of_lt_of_le (by linarith) (highest_ge hn hf _)
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (highest hn (0,r₀)) := Ioo_mem_nhdsGT hp
  obtain ⟨e,⟨he,he'⟩,hh⟩ := (hev.and ((hs.band hB hn).filter_mono nhdsWithin_le_nhds)).exists
  have hc := highest_cont hn fun g hg ↦ (hs.smooth g hg).continuous
  refine ⟨⟨t,ht,e,he,A,hs.smooth,highest hn,hc,highest hn,hc,False.elim,he',fun _ ↦ le_rfl,
    fun _ hg ↦ highest_ge hn hg,highest_at hn,?_,hh⟩⟩
  intro z hz h₀
  obtain ⟨g,hg,heq⟩ := highest_at hn z
  exact hs.localize g hg z hz (by linarith)

end Rays

end RobustWave
