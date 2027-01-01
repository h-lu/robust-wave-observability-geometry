module

public import Solution.RoofPatch

/-! Choose finitely many spatial branches on the closed working band and a smooth function for the lower plateau. -/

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
variable {h : ℝ} {α : (ℝ × X) × Vec d} {y₁ : ℝ × X}
    {E : Set (ℝ × X)} {f : Site d → ℝ} {ξ : ℝ} {D : Set X}

variable {a₀ : Spot d X}

variable {a' k : Vec d →L[ℝ] ℝ} {n : Vec d} {d₀ : Vec d → ℝ}
   {H' : TwoForm (Site d)} {f₀ : Site d → ℝ} {V₀ : Vec d → Vec d}
   {l₀ : Cov d} {z' : Site d}

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {F₁ F₂ : ℝ × X → ℝ} {A₁ A₂ : Finset (ℝ × X → ℝ)} {C₀ : Set (ℝ × X)}
variable {lo hi : ℝ} {x₀ x₁ : X}
  {D₀ D₁ D₂ : X → ℝ} {Q₀ Q₁ : Finset (X → ℝ)}


variable [T2Space X]
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Hits.finite (h : Hits A₁ lo hi m) (hs : Sides B True (Icc lo hi) R r A₁)
    (hI : IsClosed I) (hi' : I ⊆ Ioo lo hi) :
    ∃ Q : Finset (X → ℝ), (∀ g ∈ Q, Above B m g) ∧
      ∀ y ∈ B.D ∩ m ⁻¹' I, ∃ g ∈ Q, m y=g y := by
  classical
  have hc : ContinuousOn m B.D := fun _ hx ↦ (h.contAt hs hx).continuousWithinAt
  have hk := compact_part hB.2.1 hI hc
  apply hk.induction_on (p:=fun U ↦ ∃ Q : Finset (X → ℝ), (∀ g ∈ Q, Above B m g) ∧
    ∀ y ∈ U, ∃ g ∈ Q, m y=g y)
  · exact ⟨∅,by simp,fun _ h ↦ h.elim⟩
  · rintro _ _ h ⟨Q,hq,h'⟩
    exact ⟨Q,hq,fun _ hy ↦ h' _ (h hy)⟩
  · rintro _ _ ⟨Q,hq,h'⟩ ⟨T,ht,h''⟩
    refine ⟨Q ∪ T,fun g hg ↦ (Finset.mem_union.mp hg).elim (hq g) (ht g),?_⟩
    rintro y (hy|hy)
    · obtain ⟨g,hg,he⟩ := h' y hy
      exact ⟨g,Finset.mem_union_left _ hg,he⟩
    obtain ⟨g,hg,he⟩ := h'' y hy
    exact ⟨g,Finset.mem_union_right _ hg,he⟩
  intro x hx
  obtain ⟨Q,hq,h'⟩ := h.patch hB hs hx.1 (hi' hx.2)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds h',Q,hq,fun _ h ↦ h⟩

theorem Hits.plateau [SecondCountableTopology X] (h : Hits A₁ lo hi m)
    (hs : Sides B True (Icc lo hi) R r A₁)
    (ha : s < t) (ht : t < hi) :
    ∃ G, ContMDiff (Iₑ d) 𝓘(ℝ,ℝ) ∞ G ∧ ∀ x ∈ B.D,
      t ≤ G x ∧ m x ≤ G x ∧ (m x ≤ s → G x=t) ∧ (t ≤ m x → G x=hi+1) := by
  let := ChartedSpace.locallyCompactSpace (Vec d) X
  have hc : ContinuousOn m B.D := fun _ hx ↦ (h.contAt hs hx).continuousWithinAt
  have hd : Disjoint (B.D ∩ m ⁻¹' Iic s) (B.D ∩ m ⁻¹' Ici t) :=
    disjoint_left.mpr fun _ hx hy ↦ ha.not_ge (le_trans hy.2 hx.2)
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (Iₑ d)
    (compact_part hB.2.1 isClosed_Iic hc).isClosed (compact_part hB.2.1 isClosed_Ici hc).isClosed
    hd (n:=⊤)
  let G := fun y ↦ t + (hi+1-t)*χ y
  refine ⟨G,contMDiff_const.add (contMDiff_const.mul χ.contMDiff),?_⟩
  intro x hx
  have hh : t ≤ G x := le_add_of_nonneg_right (mul_nonneg (by linarith) (hχ x).1)
  have he (hm : t ≤ m x) : G x=hi+1 := by
    rw [show G x = t+(hi+1-t)*χ x from rfl,h₁.self_of_nhdsSet x ⟨hx,hm⟩]
    ring
  refine ⟨hh,?_,fun hm ↦ ?_,he⟩
  · rcases le_total (m x) t with hm|hm
    · exact hm.trans hh
    rw [he hm]
    linarith [(h.interval x).2]
  simp [G,h₀.self_of_nhdsSet x ⟨hx,hm⟩]

end Rays

end RobustWave
