module

public import Solution.WallProtection

/-! The two-stage selection constructs a real approximate Dirichlet field with uniform physical lower estimates over all positive depths. -/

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


namespace Kit.Update
def promote (s : V.Update Q₀ w) (k : ℕ) : V.Update Q₀ w where
  threshold := max s.threshold k
  power := s.power
  y := s.y
  chosen p hp := s.chosen _ (p.good_down hp (le_max_left ..))
end Kit.Update

namespace Route
omit [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem height_poly (h : Route G T F) : Poly R (G.height ∘ T.atPt) := by
  apply h.band.mono
  filter_upwards [h.depth] with i hi
  rw [Function.comp_apply,abs_of_pos (Front.current hi).pos]
  exact (Front.current hi).2.2.1.trans (le_abs_self _)

theorem price (h : Route G T F) (m : ℕ) :
    Poly R (fun i ↦ (F i).width m (G.height (T.atPt i))) :=
  (h.carrier.mul h.height_poly).pow m
end Route

namespace Anchor

def Full (Q₀ : Anchor G) (r : X → ℝ) := Q₀.Controls r fun _ _ ↦ True

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem Full.wall (h : Q₀.Full r) : Q₀.Wall r :=
  fun ht he ↦ h ht (he.mono fun _ hi ↦ ⟨hi.1,trivial⟩)

theorem first (D : Deck G r A) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Valid r A) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Valid r A ∧ Q.Wall r := by
  obtain ⟨u₀⟩ := D.wall.update hB hv 0
  refine ⟨u₀.next,rfl,u₀.valid hB hf hv,?_⟩
  intro ι R W T F ht he
  apply u₀.controls hB hf hv ht
  filter_upwards [he] with i hi
  exact ⟨hi.1,fun _ ↦ hi.2,fun hn ↦ (hn rfl).elim⟩

theorem second (D : Deck G r A) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Valid r A) (hw : Q₀.Wall r) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Valid r A ∧ Q.Full r := by
  obtain ⟨m,hm⟩ := hw.extend hB hf hv D hB.2.1
  obtain ⟨k,hk⟩ := hm.protect (D.bulk m) hB hf hv
  obtain ⟨s⟩ := (D.bulk m).update hB hv k
  let v := s.promote k
  refine ⟨v.next,rfl,v.valid hB hf hv,?_⟩
  intro ι R W T F ht he
  rcases ht.thin.split (fun i ↦ Near G r m (F i) (T.atPt i)) with ha|ha
  · apply UnitAt.lower W (ht.toRoute.price k)
    filter_upwards [ha,he,ht.valid] with i hi h₁ h₂
    exact hk _ ((F i).good_down h₂ (le_max_right ..)) _ h₁.1 hi _ (v.chosen _ h₂).cube
  apply v.controls hB hf hv ht
  filter_upwards [ha,he] with i hi h₁
  exact ⟨h₁.1,fun h ↦ (Bool.false_ne_true h).elim,fun _ ↦ le_of_not_ge hi⟩

theorem double_selection (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Valid r A) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Valid r A ∧ Q.Full r := by
  obtain ⟨D⟩ := G.deck hB hf A
  obtain ⟨Q,he,hq,hw⟩ := first D hB hf hv
  obtain ⟨U,hh,hu,hl⟩ := second D hB hf hq hw
  exact ⟨U,hh.trans he,hu,hl⟩

end Anchor

end Rays

end RobustWave
