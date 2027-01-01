module

public import Solution.Guide

/-! Smoothness of the common chart formula around each contact and ambient continuity at nearby input states. -/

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


theorem DistanceCost.regular_pair (h : DistanceCost B L₀) (hm : Raises B m)
    (ht : ∀ s ∈ I, Fits τ (2*C) b η s) (hi : i ∈ domainPair B b I) (e : ℝ) :
    ∀ᶠ u in 𝓝 i, u.2.1 ∈ I → ContinuousAt (pairCost L₀ τ m e) u := by
  filter_upwards [positions_cont.continuousAt.eventually
    (h.regular _ (domainPair_spatial hi))] with u hu
  intro hs
  have hd := pairCost_cont (i:=u) (e:=e) hu ((ht _ hs).regular _).continuousAt hm
  exact hd.comp (continuousAt_const.prodMk_nhds continuousAt_id)

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem Uses.covered (h : Uses B p C L₀ (positions i)) (hm : Raises B m)
    (ht : ∀ s ∈ I, Fits τ (2*C) b η s) (e : ℝ) :
    covered p (pairCost L₀ τ m e) i I d := by
  obtain ⟨x,A,_,hp⟩ := h
  have hi := hp.self_of_nhds
  let c := chartAt (Vec d) p
  let j := coordPair (d:=d) p i
  have hx : j.1.2 ∈ c.target := c.map_source hi.1
  have hy : j.2.2 ∈ c.target := c.map_source hi.2.1
  have hd : Tendsto (fun a : Joint d ↦ (c.symm a.1.2,c.symm a.2.2)) (𝓝 j) (𝓝 (positions i)) := by
    have hh : (c.symm j.1.2,c.symm j.2.2) = positions i :=
      Prod.ext (c.left_inv hi.1) (c.left_inv hi.2.1)
    rw [←hh]
    exact (((c.symm.continuousAt hx).comp continuousAt_snd).comp continuousAt_fst).prodMk_nhds
      (((c.symm.continuousAt hy).comp continuousAt_snd).comp continuousAt_snd)
  filter_upwards [hd.eventually hp,continuousAt_fst.eventually (target_near (z:=j.1) hx),
    continuousAt_snd.eventually (target_near (z:=j.2) hy),
    (hi.localize τ m e).eventuallyEq_nhds] with a ha h₁ h₂ hh
  intro ht'
  have hv : A.ValidPair (c (c.symm a.1.2),c (c.symm a.2.2)) := ha.2.2.2.1
  rw [c.right_inv h₁,c.right_inv h₂] at hv
  have hv' : A.ValidPair (spatial d a) := hv
  exact (hv'.adjusted_reg hB ((ht _ ht').regular _) hm e).congr_of_eventuallyEq hh

end Rays

end RobustWave
