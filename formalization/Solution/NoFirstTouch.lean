module

public import Solution.CounterAll

/-! Exclusion of first contact from the original witness, an ambient two-point comparison, and the projected moves. -/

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


def decodePair (p : X) (j : Joint d) := (decode p j.1,decode p j.2)
def coordPair (p : X) (i : (ℝ × X) × (ℝ × X)) : Joint d := (coord p i.1,coord p i.2)

theorem Walks.near (h : Walks B p g S M r) : ∀ᶠ y in 𝓝 r, Walks B p g S M y :=
  (continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually
    (Filter.Eventually.eventually_nhds h)

variable [IsManifold (Iₑ d) ∞ X]

theorem no_first_touch (hB : Admissible B) (hg : Agrees B g)
    (hF : Stays B b F) (hS : ∀ y ∈ S, y.2 ∈ B.D)
    (hl : L ⊆ S) (hc : IsClosed L) (hL : Game.Counter S R M L)
    (hi : i ∈ F ×ˢ L) (ht : i.1.1 ∈ Ioo (-b) b) (hr : R ∈ 𝓝 i.2)
    (hx : i.1.2 ∈ (chartAt (Vec d) p).source) (hy : i.2.2 ∈ (chartAt (Vec d) p).source)
    (hw : Walks B p g S M i.2)
    (hm : ∀ v ∈ F ×ˢ L, 0 ≤ Φ v) (he : Φ i = 0)
    (he' : φ =ᶠ[𝓝 (coordPair p i)] Φ ∘ decodePair p)
    (hd : ContDiffAt ℝ 2 φ (coordPair p i))
    (hp : Pass B p (coordPair p i) (fderiv ℝ φ (coordPair p i))
      (fderiv ℝ (fderiv ℝ φ) (coordPair p i))) : False := by
  let j := coordPair (d:=d) p i
  have h₁ : j.1 ∈ chartSet p F := chartSet_mem hx hi.1
  have h₂ : j.2 ∈ chartSet p L := chartSet_mem hy hi.2
  refine contact_impossible hB isClosed_closure isClosed_closure ⟨h₁,h₂⟩ ?_ ?_ hd ?_ hp
  · filter_upwards [target_near hp.x,continuousAt_fst.eventually
      (isOpen_Ioo.eventually_mem ht)] with a ha ha'
    exact fun hu ↦ witness_one hB hF hu ha' ha
  · have hh : Tendsto (decode p) (𝓝 j.2) (𝓝 i.2) := by
      have hh := (decode_regular hp.y).continuousAt.tendsto
      change Tendsto _ _ (𝓝 (decode p (coord p i.2))) at hh
      rwa [decode_coord hy] at hh
    filter_upwards [target_near hp.y,hh.eventually hw.near,hh.eventually
      (eventually_eventually_nhds.mpr hr)] with a ha hw' hr'
    intro hu
    have hmem := from_chartSet hc ha hu
    exact counter_all hB hg hw' hL ha (hS _ (hl hmem)) hmem hr'
  · have hv : φ j = 0 := by
      rw [show φ j = _ from he'.eq_of_nhds,Function.comp_apply,decodePair,coordPair,
        decode_coord hx,decode_coord hy]
      exact he
    have hb := (continuousAt_fst.eventually (target_near hp.x) :
      ∀ᶠ z in 𝓝 j, z.1.2 ∈ (chartAt (Vec d) p).target)
    have hd' := (continuousAt_snd.eventually (target_near hp.y) :
      ∀ᶠ z in 𝓝 j, z.2.2 ∈ (chartAt (Vec d) p).target)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (he'.and (hb.and hd'))]
      with a ha heq
    change φ j ≤ φ a
    rw [hv,heq.1]
    exact hm _ ⟨from_chartSet hF.closed heq.2.1 ha.1,from_chartSet hc heq.2.2 ha.2⟩

end Rays

end RobustWave
