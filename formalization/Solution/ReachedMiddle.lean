module

public import Solution.Reached
public import Solution.SupportWeight
public import Solution.Exclusion

/-! The geometric alternative converts local propagation into a quantitative estimate on a common positive time interval. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n} {φ : X → Vec n}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

namespace Propagation
open Lorentz
variable {ι : Type*} {D : Readings ι (ℝ × X)}
  {F H A₀ E₀ W₀ G₀ : Set (ℝ × X)}

omit [BorelSpace X] [SecondCountableTopology X] in
theorem Readings.middle (D : Readings ι (ℝ × X))
    (P : PairData B b H E₀) (hb : 0 < b) (h : Certificate B b H E₀)
    (hh : D.reachedᶜ ⊆ H)
    (hp : ∀ z ∈ D.reachedᶜ, Contact B b E₀ D.reachedᶜ z → z ∈ D.reached) :
    ∃ r ∈ Ioo 0 b, D.Good (Icc 0 r ×ˢ B.D) := by
  have hc : ({0} : Set ℝ) ×ˢ B.D ⊆ D.reached := by
    intro z hz
    by_contra hn
    apply h.no_witness P.body P.inside P.wallCompact.isClosed P.wall
      (F := D.reachedᶜ)
    refine ⟨D.reached_open.isClosed_compl,hh,⟨z,hn,hz.1⟩,?_⟩
    intro x hx ht S
    dsimp only
    intro hf hm he ho
    by_contra hbad
    obtain ⟨C⟩ := contact P ht hf hm he ho hbad
    exact hx (hp x hx C)
  obtain ⟨U,V,hU,_,h0,hD,hUV⟩ := generalized_tube_lemma isCompact_singleton
    P.body.2.1 D.reached_open hc
  have hN := (hU.inter (isOpen_Iio (a := b))).mem_nhds
    (show (0:ℝ) ∈ U ∩ Iio b from ⟨h0 rfl,hb⟩)
  obtain ⟨l,k,⟨hl,hk⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hN
  obtain ⟨r,hr,hr'⟩ := exists_between hk
  have hR : Icc 0 r ⊆ U := fun x hx ↦ (hs ⟨hl.trans_le hx.1,hx.2.trans_lt hr'⟩).1
  exact ⟨r,⟨hr,(hs ⟨hl.trans hr,hr'⟩).2⟩,
    D.compact (isCompact_Icc.prod P.body.2.1) ((prod_mono hR hD).trans hUV)⟩

end Propagation

end RobustWave
