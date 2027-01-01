module

public import Solution.NoFirstTouch

/-! Continuity near a vanishing step in jointly varying position, time and direction. -/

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


variable {A : Type*} [TopologicalSpace A] {u₀ : A}
    {r₀ : A → ℝ × X} {v₀ : A → Vec d} {t₀ : A → ℝ}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem step_reg (hg : Agrees B g) (hr : ContinuousAt r₀ u₀)
    (hs : (r₀ u₀).2 ∈ (chartAt (Vec d) p).source) (hm : (r₀ u₀).2 ∈ B.D)
    (hv : ContinuousAt v₀ u₀) (ht : ContinuousAt t₀ u₀) (he : t₀ u₀ = 0) :
    ∀ᶠ a in 𝓝 u₀, ContinuousAt (push B p g)
      (arc B p (coord p (r₀ a)) (v₀ a) (t₀ a)) ∧
      (step B p g (r₀ a) (v₀ a) (t₀ a)).2 ∈ B.D := by
  have hx : (coord p (r₀ u₀)).2 ∈ (chartAt (Vec d) p).target := (chartAt _ p).map_source hs
  have ha := (arc_cont hB ((coord_regular hs).continuousAt.comp hr) hx hv ht).tendsto
  rw [he,arc_zero] at ha
  exact ha.eventually (push_reg hB hg hx (by rw [Function.comp_apply,decode_coord hs]; exact hm))

theorem step_cont (hg : Agrees B g) (hr : ContinuousAt r₀ u₀)
    (hs : (r₀ u₀).2 ∈ (chartAt (Vec d) p).source) (hm : (r₀ u₀).2 ∈ B.D)
    (hv : ContinuousAt v₀ u₀) (ht : ContinuousAt t₀ u₀) (he : t₀ u₀ = 0) :
    Tendsto (fun a ↦ step B p g (r₀ a) (v₀ a) (t₀ a)) (𝓝 u₀) (𝓝 (r₀ u₀)) := by
  have hp := (step_reg hB hg hr hs hm hv ht he).self_of_nhds.1
  have hh := hp.tendsto.comp (arc_cont hB ((coord_regular hs).continuousAt.comp hr)
    ((chartAt _ p).map_source hs) hv ht).tendsto
  change Tendsto _ _ (𝓝 (step B p g (r₀ u₀) (v₀ u₀) (t₀ u₀))) at hh
  rwa [he,step_zero hs hm] at hh

theorem Walks.small (hw : Walks B p g S M r) (hg : Agrees B g)
    (hs : r.2 ∈ (chartAt (Vec d) p).source) (hm : r.2 ∈ B.D) (hk : K ∈ 𝓝 r) :
    ∃ V ∈ 𝓝 r, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ S, y ∈ V → y ∈ Game.before (M h) K := by
  have hx := (chartAt (Vec d) p).map_source hs
  obtain ⟨v,hv⟩ := exists_unit B hx (by have := hB.1; omega)
  have hn : v ≠ 0 := by rintro rfl; simp at hv
  let f := fun a : ℝ × X ↦ toUnit B p (chartAt (Vec d) p a.2) v
  have hf : ContinuousAt f r :=
    hB.toUnit_cont (((chartAt (Vec d) p).continuousAt hs).comp continuousAt_snd) hx
      continuousAt_const hn
  have ht := step_cont hB (u₀:=(r,(0:ℝ))) hg continuousAt_fst hs hm (hf.comp continuousAt_fst)
    continuousAt_snd rfl
  refine hw.both (P:=fun _ _ ↦ K) (f:=f) ?_ (fun _ _ ↦ rfl)
  filter_upwards [ht.eventually hk,continuousAt_fst.snd.eventually
    ((chartAt (Vec d) p).open_source.eventually_mem hs)] with a ha hb
  exact ⟨toUnit_unit B ((chartAt _ p).map_source hb) hn,ha⟩

end Rays

end RobustWave
