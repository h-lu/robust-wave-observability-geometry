module

public import Solution.ActionTransport
public import Solution.GermPasting

/-! An intrinsic squared length germ on a full neighborhood of the physical diagonal. -/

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


def measurePair (A : Flight B p x) (z : X × X) : ℝ :=
  A.action (chartAt (Vec d) p z.1, chartAt (Vec d) p z.2)

def Located (A : Flight B p x) (u : X) : Prop :=
  u ∈ (chartAt (Vec d) p).source ∧ A.Prepared (chartAt (Vec d) p u)

theorem Located.near {A : Flight B p x} {u : X} (h : Located A u) :
    ∀ᶠ v in 𝓝 u, Located A v :=
  ((chartAt (Vec d) p).open_source.eventually_mem h.1).and
    (((chartAt (Vec d) p).continuousAt h.1).eventually h.2.near)

variable [IsManifold (Iₑ d) ∞ X] {q : X} {u₀ : X}
theorem Located.independent {A : Flight B p x} {A' : Flight B q y}
    (hB : Admissible B) (h : Located A u₀) (h' : Located A' u₀) :
    measurePair A =ᶠ[𝓝 (u₀,u₀)] measurePair A' := by
  let C := chartAt (Vec d) p
  let D := chartAt (Vec d) q
  have hp : C u₀ ∈ (changeChart p q).source :=
    ⟨C.map_source h.1,by change C.symm (C u₀) ∈ D.source; rw [C.left_inv h.1]; exact h'.1⟩
  have he (z) (hz : z ∈ C.source) : changeChart p q (C z) = D z := by
    change D (C.symm (C z)) = _
    rw [C.left_inv hz]
  have hs : A'.Prepared (changeChart p q (C u₀)) := by rw [he _ h.1]; exact h'.2
  have ht : Tendsto (fun b : X × X ↦ (C b.1,C b.2)) (𝓝 (u₀,u₀)) (𝓝 (C u₀,C u₀)) :=
    ((C.continuousAt h.1).comp (continuousAt_fst (p:=(u₀,u₀)))).tendsto.prodMk_nhds
      ((C.continuousAt h.1).comp (continuousAt_snd (p:=(u₀,u₀)))).tendsto
  filter_upwards [ht.eventually (h.2.map_action hB hp hs),
    continuousAt_fst.eventually (C.open_source.eventually_mem h.1),
    continuousAt_snd.eventually (C.open_source.eventually_mem h.1)] with z hz hz₁ hz₂
  change A.action (C z.1,C z.2) =
    A'.action (changeChart p q (C z.1),changeChart p q (C z.2)) at hz
  rw [he _ hz₁,he _ hz₂] at hz
  exact hz

structure Center (B : Body d X) where
  atPt : X
  coord : Vec d
  ray : Flight B atPt coord

def LengthGerm (B : Body d X) (L : X × X → ℝ) : Prop :=
  ∀ u ∈ B.D, ∀ (p : X) (x : Vec d) (A : Flight B p x), Located A u →
    L =ᶠ[𝓝 (u,u)] measurePair A

theorem length_exists [T2Space X] (hB : Admissible B) : ∃ L, LengthGerm B L := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  let U := fun i : Center B ↦ {z : X × X | Located i.ray z.1}
  let f := fun i : Center B ↦ measurePair i.ray
  have hk := hB.2.1.image (show Continuous (fun u : X ↦ (u,u)) from
    continuous_id.prodMk continuous_id)
  have hu : ∀ z ∈ (fun u : X ↦ (u,u)) '' B.D, ∃ i, U i ∈ 𝓝 z := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨A⟩ := flight hB (mem_chart_target (Vec d) u)
    have ha : Located A u := ⟨mem_chart_source _ _,A.prepared hB⟩
    exact ⟨⟨u,_,A⟩,continuousAt_fst.eventually ha.near⟩
  obtain ⟨L,hL⟩ := paste_germs hk U f hu (by
    rintro _ ⟨u,hu,rfl⟩ i j hi hj
    exact Located.independent hB hi hj)
  exact ⟨L,fun u hu p x A h ↦ hL _ ⟨u,hu,rfl⟩ ⟨p,x,A⟩ h⟩

end Rays

end RobustWave
