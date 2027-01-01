module

public import Solution.FaceDepot

/-! Compactness gives a finite family of coordinate patches retaining the correct active face at each tie. -/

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

open Real Lorentz.Repair
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {b l a μ k σ : ℝ} {j : ℕ} {q : ℝ × X} {g : ℝ × X → ℝ}
  {E : Set (ℝ × X)} {o : X} {stat : Prop} {G : Front B b E o stat}
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}


namespace Front
def activeSet (G : Front B b E o stat) (f : ℝ × X → ℝ) :=
  cylinder B (J G.top) ∩ {q | 0 ≤ G.depth q ∧ G.inside q ≤ G.pad ∧ -f q = G.depth q}

theorem active_compact (hB : Admissible B) (hf : f ∈ G.faces) : IsCompact (G.activeSet f) :=
  (isCompact_Icc.prod hB.2.1).inter_right ((isClosed_le continuous_const G.cont).inter
    ((isClosed_le G.cin continuous_const).inter
    (isClosed_eq (G.smooth f hf).continuous.neg G.cont)))
end Front

structure Deck (G : Front B b E o stat) (r : X → ℝ) (A : MassLaw d X) where
  s : Finset (Depot G r A)
  covers : ∀ q ∈ cylinder B (J G.top), 0 ≤ G.depth q → G.inside q ≤ G.pad →
    ∃ U ∈ s, q ∈ U.P.inner ∧ -U.f q = G.depth q

variable [IsManifold (Iₑ d) ∞ X]

theorem Front.subcover (hB : Admissible B) (hr : Factor B r) (A : MassLaw d X)
    (hf : f ∈ G.faces) :
    ∃ s : Finset (Depot G r A), ∀ q ∈ G.activeSet f, ∃ U ∈ s, q ∈ U.P.inner ∧ U.f = f := by
  let Y := {U : Depot G r A // U.f = f}
  have hh : G.activeSet f ⊆ ⋃ U : Y, U.val.P.inner := by
    intro q hq
    obtain ⟨M,hM,he⟩ := point_exists hr (G.smooth f hf) hq.1.2
      (G.sharp f hf q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
    obtain ⟨C,rfl⟩ := scene_exists hB M A
    obtain ⟨P⟩ := C.panel hB
    obtain ⟨U,hu,hi⟩ := P.depot G hf
    exact mem_iUnion.mpr ⟨⟨U,hu⟩,hi.symm ▸ P.central hM he⟩
  obtain ⟨s,hs⟩ := (active_compact hB hf).elim_finite_subcover
    (fun U : Y ↦ U.val.P.inner) (fun U ↦ U.val.P.interior) hh
  refine ⟨s.image Subtype.val,fun q hq ↦ ?_⟩
  obtain ⟨U,hU,hi⟩ := mem_iUnion₂.mp (hs hq)
  exact ⟨U.val,Finset.mem_image_of_mem _ hU,hi,U.property⟩

theorem Front.deck (G : Front B b E o stat) (hB : Admissible B) (hr : Factor B r)
    (A : MassLaw d X) : Nonempty (Deck G r A) := by
  choose s hs using fun f : G.faces ↦ subcover hB hr A f.property
  refine ⟨⟨G.faces.attach.biUnion s,fun q hq h₁ h₂ ↦ ?_⟩⟩
  obtain ⟨f,hf,he⟩ := G.attains q
  obtain ⟨U,hU,hi,hf'⟩ := hs ⟨f,hf⟩ q ⟨hq,h₁,h₂,he⟩
  exact ⟨U,Finset.mem_biUnion.mpr ⟨_,Finset.mem_attach ..,hU⟩,hi,hf'.symm ▸ he⟩

end Rays

end RobustWave
