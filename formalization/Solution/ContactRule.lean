module

public import Solution.HigherWall

/-! Compactness gives simultaneous strict inequalities at every zero in every applicable chart. -/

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


def domainPair (B : Body d X) (b : ℝ) (I : Set ℝ) := slab B b ×ˢ (I ×ˢ B.D)

def ContactRule (P : Grid B) (b : ℝ) (I : Set ℝ)
    (Φ : (ℝ × X) × (ℝ × X) → ℝ) (τ : TimeCost) : Prop :=
  ∀ H ∈ P.tiles, ∀ i ∈ domainPair B b I, H.reaches (positions i) → Φ i = 0 →
    GoodPair B H.p Φ i (fderiv ℝ τ (times i) (0,1))

variable {I : Set ℝ} {H₀ : Tile B} {a₁ : ℝ} {r₀ : X}

theorem domainPair_spatial (hi : i ∈ domainPair B b I) : positions i ∈ B.D ×ˢ B.D :=
  ⟨hi.1.2,hi.2.2⟩

variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Handles.rule (h : Handles P C η L₀) (hL : DistanceCost B L₀) (hm : Higher B m)
    (hI : IsCompact I) (ht : ∀ s ∈ I, Fits τ (2*C) b η s) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ContactRule P b I (pairCost L₀ τ m e) τ := by
  apply P.tiles.finite_toSet.eventually_all.mpr
  intro H hH
  have hc : IsCompact (domainPair B b I) :=
    (isCompact_Icc.prod hB.2.1).prod (hI.prod hB.2.1)
  apply uniform hc
  intro μ hμ f i hi hf hfi
  have he : Tendsto (fun e : ℝ ↦ e) μ (𝓝 0) := tendsto_id.mono_left (hμ.trans nhdsWithin_le_nhds)
  have hp := positions_cont.continuousAt.tendsto.comp hfi
  have h₁ := ht _ hi.2.1
  by_cases hr : H.reaches (positions i)
  · by_cases hz : pairCost L₀ τ m 0 i = 0
    · have hh := hm.bound le_rfl (domainPair_spatial hi) hz.le
      have hu : L₀ (positions i) ≤ η^2/2 := by
        have hn : -(η^2)/2 < τ (times i) := h₁.short _
        linarith
      obtain ⟨x,A,ha,hp'⟩ := h H hH _ (domainPair_spatial hi) hr hu
      have hi' := hp'.self_of_nhds
      let j := coordPair (d:=d) H.p i
      have hv : A.Controlled (spatial d j) C := ha
      have hz' : together A.action τ j = 0 := by
        simp only [pairCost,zero_mul,add_zero,hi'.2.2.1.eq_of_nhds] at hz
        exact hz
      have hg := hv.around hB (h₁.regular _) hm.toRaises (h₁.transfer _) hz'
      have hn := (coordPair_cont (i:=i) hi'.1 hi'.2.1).tendsto.comp hfi
      filter_upwards [hp.eventually hp',(he.prodMk_nhds hn).eventually hg,hf,
        (show ∀ᶠ e : ℝ in μ, 0 < e from hμ self_mem_nhdsWithin)] with e ha' hb hf' he'
      exact fun _ _ ↦ ha'.good hB (domainPair_spatial hf')
        ((ht _ hf'.2.1).regular _) hm.toRaises he' hb
    have hd := pairCost_cont (e:=0) (i:=i) (hL.cont _ (domainPair_spatial hi))
      (h₁.regular _).continuousAt hm.toRaises
    filter_upwards [(he.prodMk_nhds hfi).eventually (hd.eventually (isOpen_ne.mem_nhds hz))]
      with e hh
    exact fun _ hzero ↦ (hh hzero).elim
  filter_upwards [hp.eventually (Tile.near hr)] with e hne
  exact fun hreach ↦ (hne hreach).elim

end Rays

end RobustWave
