module

public import Solution.JetVariation

/-! A common germ controls all sufficiently short chords and all nearby geodesics inside the body. -/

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


def PatchAt (A : Flight B p x) (L : X × X → ℝ) (z : X × X) : Prop :=
  z.1 ∈ (chartAt (Vec d) p).source ∧ z.2 ∈ (chartAt (Vec d) p).source ∧
  L =ᶠ[𝓝 z] measurePair A ∧ A.ValidPair (localPair p z) ∧
  (z ∈ B.D ×ˢ B.D → A.Stays (localPair p z))

def Uses (B : Body d X) (p : X) (C : ℝ) (L : X × X → ℝ) (z : X × X) : Prop :=
  ∃ (x : Vec d) (A : Flight B p x), A.Controlled (localPair p z) C ∧
    ∀ᶠ z' in 𝓝 z, PatchAt A L z'

variable {r₀ : X}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem LengthGerm.chords (hw : WeakWall B) (h : LengthGerm B L₀) (hr : r₀ ∈ B.D)
    (hp : r₀ ∈ (chartAt (Vec d) p).source) :
    ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (r₀,r₀), ∀ D ≥ C, Uses B p D L₀ z := by
  let c := chartAt (Vec d) p
  obtain ⟨A⟩ := flight hB (c.map_source hp)
  have hh := A.prepared hB
  have hw' : ∀ᶠ a in 𝓝 (c r₀,c r₀), c.symm a.1 ∈ B.D → c.symm a.2 ∈ B.D →
      A.Stays a := by
    by_cases hi : r₀ ∈ interior B.D
    · exact (hh.inside (by rw [c.left_inv hp]; exact hi)).mono fun _ ha _ _ ↦ ha
    obtain ⟨ρ,hρ⟩ := boundary_at hB (c.map_source hp)
      (by rw [c.left_inv hp]; exact ⟨subset_closure hr,hi⟩)
    exact hh.wall hB hw hρ
  obtain ⟨C,hC,hc⟩ := hh.control hB
  have he := (h _ hr _ _ A ⟨hp,hh⟩).eventuallyEq_nhds
  have hs := c.open_source.eventually_mem hp
  have ht : ContinuousAt (localPair (d:=d) p) (r₀,r₀) := localPair_cont hp hp
  have hv := ht.eventually hc
  have hm : ∀ᶠ z in 𝓝 (r₀,r₀), PatchAt A L₀ z := by
    filter_upwards [he,continuousAt_fst.eventually hs,continuousAt_snd.eventually hs,hv,
      ht.eventually hw'] with z hz hx hy ha hb
    refine ⟨hx,hy,hz,ha.2.1,fun hd ↦ hb ?_ ?_⟩
    · exact (c.left_inv hx).symm ▸ hd.1
    · exact (c.left_inv hy).symm ▸ hd.2
  refine ⟨C,hC,?_⟩
  filter_upwards [hv,hm.eventually_nhds] with z hz ha
  exact fun D hD ↦ ⟨_,A,hz.mono hD,ha⟩

end Rays

end RobustWave
