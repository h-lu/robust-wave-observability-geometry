module

public import Solution.BoundedJourney
public import Solution.PulseDecay

/-! Stationarity allows a fixed spatial height and compact nested central regions throughout the time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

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
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
variable {o : X} {E : Set (ℝ × X)} {G₀ : Front B b₀ E o True}


structure Layout (G₀ : Front B b₀ E o True) (r : X → ℝ) where
  C : Pulse G₀
  P : Plan B r
  height : ∀ q, P.φ q = C.φ (0,q)
  χ : X → ℝ
  smooth : Nice χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  off : ∀ z, G₀.inside z ≤ C.a → fixed χ =ᶠ[𝓝 z] 0
  on : ∀ z, z.2 ∈ P.O → C.a ≤ G₀.inside z ∧ χ z.2 = 1
  large : ∀ z, 2*C.a ≤ G₀.inside z → z.2 ∈ P.O
  K : Set X
  core : ∀ x ∈ B.D, 2*C.a ≤ G₀.inside (0,x) → K ∈ 𝓝 x
  s : ℝ
  margin : G₀.top < s
  extent : s < P.b
  chosen : P.Selected s K

theorem layout [SecondCountableTopology X] (G₀ : Front B b₀ E o True)
    (hB : Admissible B) (hr : Factor B r) (hb : 0 < b₀) : Nonempty (Layout G₀ r) := by
  let := ChartedSpace.locallyCompactSpace (Vec (d+1)) X
  obtain ⟨C⟩ := G₀.pulse
  have ha := C.pos
  let g := fun x ↦ G₀.inside (0,x)
  have hg : Continuous g := G₀.cin.comp (continuous_const.prodMk continuous_id')
  have he (z : ℝ × X) : G₀.inside z = g z.2 := G₀.steady trivial _ _
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed Iₘ
    (isClosed_le hg (continuous_const (y:=C.a)))
    (isClosed_le (continuous_const (y:=5*C.a/4)) hg)
    (Set.disjoint_left.mpr fun q (hx : g q ≤ C.a) (hy : 5*C.a/4 ≤ g q) ↦ by linarith) (n:=⊤)
  obtain ⟨Q,δ,hf⟩ := fitted hB.1
  obtain ⟨L⟩ := chart_list hB hr
  have ht := hb.trans G₀.longer
  let P : Plan B r := ⟨hB,hr,L,G₀.top+2,by linarith,Q,δ,hf,fun q ↦ C.φ (0,q),
    C.regular.comp (contMDiff_const.prodMk contMDiff_id),
    {x | 5*C.a/4 < g x},{x | 3*C.a/2 ≤ g x},
    isOpen_lt continuous_const hg,isClosed_le continuous_const hg,
    fun x hx ↦ lt_of_lt_of_le (by linarith : 5*C.a/4 < 3*C.a/2) hx⟩
  obtain ⟨M,hM,hin,_⟩ := exists_compact_between hB.2.1 isOpen_univ (subset_univ _)
  let K := {x | 7*C.a/4 ≤ g x}
  let K' := M ∩ {x | 15*C.a/8 ≤ g x}
  have hc : IsCompact K' := hM.inter_right (isClosed_le continuous_const hg)
  have hi : K ⊆ interior P.I := by
    intro q hq
    exact mem_interior_iff_mem_nhds.mpr (hg.continuousAt.eventually_const_le
      (lt_of_lt_of_le (by linarith : 3*C.a/2 < 7*C.a/4) hq))
  have hh : K' ⊆ interior K := by
    intro q hq
    exact mem_interior_iff_mem_nhds.mpr (hg.continuousAt.eventually_const_le
      (lt_of_lt_of_le (by linarith : 7*C.a/4 < 15*C.a/8) hq.2))
  have hs : G₀.top+1 < P.b := by change _ < G₀.top+2; linarith
  obtain ⟨U⟩ := select hs (isClosed_le continuous_const hg) hi hc hh
  refine ⟨C,P,fun _ ↦ rfl,χ,χ.contMDiff,hχ,?_,?_,?_,K',?_,_,by linarith,hs,U⟩
  · intro z hz
    rw [he] at hz
    have hu : (χ : X → ℝ) =ᶠ[𝓝 z.2] 0 := h₀.filter_mono (nhds_le_nhdsSet hz)
    exact hu.comp_tendsto (continuousAt_snd (p:=z))
  · intro z hz
    rw [he]
    change 5*C.a/4 < g z.2 at hz
    exact ⟨by linarith,(show (χ : X → ℝ) =ᶠ[𝓝 z.2] 1 from
      h₁.filter_mono (nhds_le_nhdsSet hz.le)).eq_of_nhds⟩
  · intro z hz
    change 5*C.a/4 < g z.2
    rw [he] at hz
    linarith
  intro x hx hh
  exact inter_mem (mem_interior_iff_mem_nhds.mp (hin hx))
    (hg.continuousAt.eventually_const_le (lt_of_lt_of_le
      (by linarith : 15*C.a/8 < 2*C.a) hh))

end Recovery.Compass.Plan

end RobustWave
