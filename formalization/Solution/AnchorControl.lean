module

public import Solution.AnchorUpdate

/-! Propagation of the trial hypotheses through a selected family and uniform lower bounds on its target set. -/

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
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


namespace Anchor

def Controls (Q₀ : Anchor G) (r : X → ℝ) (D : Fuel → ℝ × X → Prop) :=
  ∀ {ι : Type} {R : Scale ι} {W : Weight R} {T : Track d X W} {F : ι → Fuel},
    Q₀.Test r T F → (∀ᶠ i in R.l, G.Active (T.atPt i) ∧ D (F i) (T.atPt i)) →
      UnitAt W 0 (T.get (Q₀.score ∘ F))

theorem Valid.score (h : Q₀.Valid r A) (hB : Admissible B) (ht : Q₀.Test r T F) :
    Jets T 0 false (Q₀.score ∘ F) :=
  (h.field ht).field.size (h.weight ht) (T.weigh ht.weighs) hB

end Anchor

namespace Kit.Update
variable (u₀ : V.Update Q₀ w) (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Valid r A)
include hB hf hv

theorem valid : u₀.next.Valid r A := by
  constructor
  · intro ι R W T F ht
    exact hv.weight (u₀.tests ht).1
  · intro ι R W T F ht
    obtain ⟨hh,he,ha⟩ := u₀.tests ht
    exact approx hB hf hv hh (he.mono fun _ h ↦ h.ready) ha
      (he.mono fun _ h ↦ h.cube) (fun _ ↦ w)
  · intro ι R W T F ht
    exact hv.deep (u₀.tests ht).1
  · intro ι R W T F ht hg
    obtain ⟨hh,he,ha⟩ := u₀.tests ht
    exact deep hB hf hv hh (he.mono fun _ h ↦ h.ready) ha
      (he.mono fun _ h ↦ h.cube) (fun _ ↦ w) hg

theorem controls : u₀.next.Controls r V.Target := by
  intro ι R W T F ht
  exact lower hB hf hv (u₀.tests ht).1 (u₀.tests ht).2.1

end Kit.Update

namespace Anchor
variable {D₁ : Fuel → ℝ × X → Prop}

def Paid (Q₀ : Anchor G) (m : ℕ) (p₀ : Fuel) (q : ℝ × X) :=
  1 ≤ p₀.width m (G.height q) * Q₀.score p₀ q

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Controls.uniform (h : Q₀.Controls r D₁) (hB : Admissible B) (hf : Factor B r) :
    ∃ m, ∀ p₀ : Fuel, p₀.Good m → ∀ q, G.Active q → D₁ p₀ q → Q₀.Paid m p₀ q := by
  suffices ∃ m, ∀ z : Fuel × ℝ × X, z.1.Good m → 1 ≤ G.height z.2 →
      G.Active z.2 → D₁ z.1 z.2 → Q₀.Paid m z.1 z.2 by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun p hp q ↦ hm (p,q) hp (G.height_one _)⟩
  apply power_test Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht hg hd he
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, (F i).Good Q₀.threshold :=
    (ht.eventually (eventually_ge_atTop Q₀.threshold)).mono fun i hi ↦ (F i).good_down (hg i) hi
  rcases hh.thin.split (fun i ↦ G.Active (Z i) ∧ D₁ (F i) (Z i)) with hq|hq
  · obtain ⟨W,T,hz,hT⟩ := Q₀.track (Z:=Z) hB hf hh ha
      (hq.mono fun _ hi ↦ ⟨hi.1,Front.current hi.1.2⟩)
    have hu := h hT (by rwa [hz])
    have hs := Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ Q₀.score_nonneg ..) ht
    unfold Track.get at hs
    rw [hz] at hs
    filter_upwards [hs] with i hi _ _
    rw [he] at hi
    exact hi
  exact hq.mono fun _ hi ha hd ↦ (hi ⟨ha,hd⟩).elim
end Anchor

end Rays

end RobustWave
