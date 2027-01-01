module

public import Solution.ReadingChart

/-! Passage of local identities from the open body to a boundary point by continuity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}


def view (p : X) (a : X → ℝ) := a ∘ (chartAt (Vec (d+1)) p).symm

omit [IsManifold Iₘ ∞ X] in
structure Agrees (B : Body (d+1) X) (p : X) (x : V) (f g : V → ℝ) : Prop where
  target : x ∈ (chartAt (Vec (d+1)) p).target
  germ : ∀ᶠ y in 𝓝 x, (chartAt (Vec (d+1)) p).symm y ∈ interior B.D → f =ᶠ[𝓝 y] g

omit [MeasurableSpace X] in
theorem view_smooth (hx : x ∈ (cₚ).target) (ha : Nice a) : SmAt (view p a) x :=
  field_reg hx (ha _)

section
omit [IsManifold Iₘ ∞ X]
namespace Agrees

theorem near (h : Agrees B p x f g) : ∀ᶠ y in 𝓝 x, Agrees B p y f g := by
  filter_upwards [h.germ.eventually_nhds,(cₚ).open_target.mem_nhds h.target] with y hg ht
  exact ⟨ht,hg⟩

theorem of_interior (hx : x ∈ (cₚ).target)
    (he : ∀ᶠ y in 𝓝 x, (cₚ).symm y ∈ interior B.D → f y = g y) :
    Agrees B p x f g := by
  refine ⟨hx,?_⟩
  filter_upwards [he.eventually_nhds,(cₚ).open_target.mem_nhds hx] with y hh ht hy
  filter_upwards [hh,((cₚ).symm.continuousAt ht).eventually
    (isOpen_interior.mem_nhds hy)] with z hz hi
  exact hz hi

theorem symm (h : Agrees B p x f g) : Agrees B p x g f :=
  ⟨h.target,h.germ.mono fun _ he hu ↦ (he hu).symm⟩

theorem trans (h : Agrees B p x f g) (h' : Agrees B p x g u) : Agrees B p x f u := by
  refine ⟨h.target,?_⟩
  filter_upwards [h.germ,h'.germ] with y hy he hu
  exact (hy hu).trans (he hu)

theorem op (h : Agrees B p x f g) (P : Model (d+1)) : Agrees B p x (P.op f) (P.op g) :=
  ⟨h.target,h.germ.mono fun _ he hu ↦ P.op_germ (he hu)⟩

theorem sub (h : Agrees B p x f g) (h' : Agrees B p x u v) : Agrees B p x (f-u) (g-v) := by
  refine ⟨h.target,?_⟩
  filter_upwards [h.germ,h'.germ] with y hy he hu
  exact (hy hu).sub (he hu)

theorem act (h : Agrees B p x f g) (L : Directions (d+1) k) (i) :
    Agrees B p x (L.act i f) (L.act i g) :=
  ⟨h.target,h.germ.mono fun _ he hu ↦ L.act_germ (he hu) i⟩

theorem eval (h : Agrees B p x f g) (hB : Admissible B) (hx : (cₚ).symm x ∈ B.D)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) : f x = g x := by
  let c := cₚ
  have ht := h.target
  have ha : x ∈ c.symm.source ∩ c.symm ⁻¹' closure (interior B.D) :=
    ⟨ht, by rw [hB.2.2.2.1]; exact hx⟩
  rw [c.symm.preimage_closure] at ha
  apply tendsto_nhds_unique_of_frequently_eq hf.tendsto hg.tendsto
  exact ((mem_closure_iff_frequently.mp ha.2).and_eventually h.germ).mono fun _ hh ↦
    (hh.2 hh.1).eq_of_nhds

end Agrees

end
omit [IsManifold Iₘ ∞ X] in
theorem agrees_shift (ha : Nice a) (h : Agrees B p x f (view p a))
    (hP : ∀ᶠ y in 𝓝 x, MatchesAt B p P y) :
    Agrees B p x (P.op f) (view p (Compatible.op B a)) := by
  apply (h.op P).trans
  exact Agrees.of_interior h.target (hP.mono fun _ hy _ ↦ hy.2 a ha)

end Recovery

end RobustWave
