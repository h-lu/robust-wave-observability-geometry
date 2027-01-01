module

public import Solution.KitLower

/-! After selection the updated field can serve as the starting field for a further family. -/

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


namespace Front
omit [IsManifold (Iₑ d) ∞ X] [T2Space X]

def index (G : Front B b E o stat) (q : ℝ × X) := bandOf (G.depth q)
def height (G : Front B b E o stat) (q : ℝ × X) := bandNo (G.index q)

theorem height_one (G : Front B b E o stat) (q : ℝ × X) : 1 ≤ G.height q := bandNo_one _
theorem current (hq : 0 < G.depth q) : InBand (G.height q) (G.depth q) := in_band hq

end Front

namespace Kit

def Target (V : Kit G r A n) (p₀ : Fuel) (q : ℝ × X) :=
  (V.mode.flag → r q.2 = 0) ∧ (¬V.mode.flag → (p₀.width V.m (G.height q))⁻¹ ≤ r q.2)

theorem lower (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Valid r A) (ht : Q₀.Test r T F)
    (hc : ∀ᶠ i in R.l, V.Chosen Q₀ (F i) w m (u i))
    (he : ∀ᶠ i in R.l, G.Active (T.atPt i) ∧ V.Target (F i) (T.atPt i)) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) w (u i)) := by
  rcases ht.thin.split (fun i ↦ G.inside (T.atPt i) ≤ G.pad) with hi|hi
  · have hh : ∀ᶠ i in R.l, ∃ U ∈ V.deck.s, V.Eligible U (F i) (G.index (T.atPt i)) (T.atPt i) := by
      filter_upwards [hi,he] with i hi he
      obtain ⟨U,hU,hq,hf'⟩ := V.deck.covers _ he.1.1 he.1.2.le hi
      exact ⟨U,hU,he.1.1,⟨hq,hf',hf.nonnegative he.1.1.2,Front.current he.1.2⟩,he.2⟩
    obtain ⟨U,hU,h'⟩ := fixed_member ht.thin hh
    exact eligible_lower (t₁:=G.index ∘ T.atPt) hB hv ht hc hU h'
  exact deep hB hf hv ht (hc.mono fun _ h ↦ h.ready)
    (he.mono fun _ h ↦ Apron.inner _ _ _ h.1.2 (hf.nonnegative h.1.1.2))
    (hc.mono fun _ h ↦ h.cube) (fun _ ↦ w) (hv.deep ht (hi.mono fun _ h ↦ lt_of_not_ge h))

structure Update (V : Kit G r A n) (Q₀ : Anchor G) (e : ℕ) where
  threshold : ℕ
  power : ℕ
  y : Fuel → Coeff G r A
  chosen : ∀ p₀ : Fuel, p₀.Good threshold → V.Chosen Q₀ p₀ e power (y p₀)

theorem update (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Valid r A) (e : ℕ) :
    Nonempty (V.Update Q₀ e) := by
  obtain ⟨k,m,y,hy⟩ := V.select hB hv e
  exact ⟨⟨k,m,y,hy⟩⟩

namespace Update
variable (u₀ : V.Update Q₀ w)

def next : Anchor G where
  H := Q₀.H
  field p₀ := V.trial Q₀ p₀ w (u₀.y p₀)
  threshold := u₀.threshold
  width := max Q₀.width V.w
  major := Q₀.major

omit [IsManifold (Iₑ d) ∞ X] [T2Space X]
theorem tests (ht : u₀.next.Test r T F) :
    Q₀.Test r T F ∧ (∀ᶠ i in R.l, V.Chosen Q₀ (F i) w u₀.power (u₀.y (F i))) ∧
    (∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i)) := by
  have hh := ht.valid.mono fun i hi ↦ u₀.chosen (F i) hi
  exact ⟨⟨ht.toRoute,ht.physical,hh.mono fun _ h ↦ h.good,
    (ht.apron.and ht.depth).mono fun _ hi ↦ hi.1.shrink hi.2 (le_max_left ..),ht.weighs⟩,hh,
    (ht.apron.and ht.depth).mono fun _ hi ↦ hi.1.shrink hi.2 (le_max_right ..)⟩

end Update
end Kit

end Rays

end RobustWave
