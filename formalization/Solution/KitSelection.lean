module

public import Solution.KitRisk

/-! Simultaneous real coefficient selection across every eligible chart and every reciprocal-height band. -/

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
variable {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}
open Packet
variable {F : ι → Fuel} {Z : ι → ℝ × X} {J₁ : ι → ℝ}
  {Y : ι → Site d} {L₁ : ι → Site n} {U : Depot G r A}
  {V : Kit G r A n} {Q₀ : Anchor G} {H₀ : Family ι X} {u : ι → Coeff G r A}
  {y : Coeff G r A} {j₀ : ℕ} {t₁ : ι → ℕ} {D₀ : Mode d n}


namespace Kit

variable (V : Kit G r A n)

def domain (Q₀ : Anchor G) (U : Depot G r A) (p₀ : Fuel) (e j m : ℕ) :=
  U.place V.mode '' {q | V.Eligible U p₀ j q ∧ Select.Control (cost p₀ j m)
    (V.readings Q₀ U p₀ e j (U.place V.mode q))}

structure Chosen (Q₀ : Anchor G) (p₀ : Fuel) (e m : ℕ) (y : Coeff G r A) : Prop where
  good : p₀.Good Q₀.threshold
  ready : V.deck.Ready p₀
  cube : y ∈ Select.cube (Key G r A)
  win : ∀ U ∈ V.deck.s, ∀ j q, V.Eligible U p₀ j q →
    Select.cutoff n (cost p₀ j m) (V.portion j) <
      (V.readings Q₀ U p₀ e j (U.place V.mode q) y).size ∨
    1 ≤ budget p₀ j m * V.gain Q₀ p₀ e y q

variable {V}

theorem Issued.site (h : V.Issued Q₀ p₀ w j m) (hu : U ∈ V.deck.s) :
    Select.Site (cost p₀ j m) (V.domain Q₀ U p₀ w j m) (V.readings Q₀ U p₀ w j) := by
  apply Select.Budget.site (F:=V.data Q₀ U p₀ w j) (budget_pos p₀ j m).le
  · rintro _ ⟨q,hq,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (h U hu q hq.1).small
  · rintro _ ⟨q,hq,rfl⟩
    exact hq.2
  rintro u hu' _ ⟨q,hq,rfl⟩
  exact (h U hu q hq.1).measured u hu'

theorem choose (hg : p₀.Good Q₀.threshold) (ht : V.deck.Ready p₀)
    (h : ∀ j, V.Issued Q₀ p₀ w j m) :
    ∃ y, V.Chosen Q₀ p₀ w m y := by
  obtain ⟨y,hy,he⟩ := Select.simultaneous (J:=V.deck.s × ℕ)
    (K:=fun p ↦ cost p₀ p.2 m) (S:=fun p ↦ V.domain Q₀ p.1.val p₀ w p.2 m)
    (F:=fun p ↦ V.readings Q₀ p.1.val p₀ w p.2) (μ:=V.quota)
    (fun k ↦ (h k.2).site k.1.property) (fun k ↦ V.portion_mem k.2) V.quota_sum V.quota_risk
  refine ⟨y,hg,ht,hy,?_⟩
  intro U hU j q hq
  rcases (h j U hU q hq).clear with hh|hh
  · exact Or.inl (he (⟨U,hU⟩,j) _ ⟨q,⟨hq,hh⟩,rfl⟩)
  exact Or.inr (hh y hy)

theorem select [IsManifold (Iₑ d) ∞ X] [T2Space X]
    (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Valid r A) (e : ℕ) :
    ∃ k m : ℕ, ∃ y : Fuel → Coeff G r A, ∀ p₀ : Fuel, p₀.Good k → V.Chosen Q₀ p₀ e m (y p₀) := by
  obtain ⟨m,hm⟩ := V.issue hB hv e
  obtain ⟨a,ha⟩ := V.deck.threshold
  let k := max m (max a Q₀.threshold)
  have hh (p₀ : Fuel) : ∃ y, p₀.Good k → V.Chosen Q₀ p₀ e m y := by
    by_cases hg : p₀.Good k
    · obtain ⟨y,hy⟩ := choose (p₀.good_down hg (show Q₀.threshold ≤ k by unfold k; omega))
        (ha p₀ (p₀.good_down hg (by unfold k; omega))) (hm p₀ (p₀.good_down hg (by unfold k; omega)))
      exact ⟨y,fun _ ↦ hy⟩
    exact ⟨0,fun h ↦ (hg h).elim⟩
  choose y hy using hh
  exact ⟨k,m,y,hy⟩

end Kit

end Rays

end RobustWave
