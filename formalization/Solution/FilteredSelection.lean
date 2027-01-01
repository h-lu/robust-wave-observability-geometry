module

public import Solution.FilteredLimits

/-! Two-stage selection for allowed parameters. The second stage leaves the wall estimate effective. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

variable {g₀ : Fuel → Prop}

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
def WallCheck (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) := Q₀.Guards g₀ r fun _ q ↦ r q.2 = 0
def collarOn (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) (K : Set X) (m : ℕ) :=
  ∀ p₀ : Fuel, p₀.Meets g₀ m → ∀ q ∈ J G.top ×ˢ K, 0 < G.depth q →
    |r q.2| ≤ (p₀.width m (G.height q))⁻¹ → Q₀.Paid m p₀ q
end Anchor

theorem TrackProbe.paid (h : TrackProbe g₀ Q₀ r R F Z q) (hB : Admissible B)
    (hv : Q₀.Steady g₀ r A) (hw : Q₀.WallCheck g₀ r)
    (D : Deck G r A) {α₀ : ι → ℕ} (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, 1 ≤ R.ρ i ^ α₀ i * Q₀.score (F i) (Z i) := by
  have := h.pass.thin.live
  have hd : 0 ≤ G.depth q :=
    ge_of_tendsto (G.cont.continuousAt.tendsto.comp h.tend) (h.depth.mono fun _ hi ↦ hi.le)
  rcases le_or_gt (G.inside q) G.pad with hi|hi
  · obtain ⟨U,_,hq,_⟩ := D.covers _ h.physical hd hi
    obtain ⟨W,T,he,ht,_,_⟩ := h.nearby_test hq (h.feet hq).1
    have hu := hw ht (by rw [he]; exact h.foot_active hq)
    unfold Track.get at hu
    rw [he] at hu
    exact Kit.Survey.paid (hu.stable (h.score_shift hq hB hv))
      (Eventually.of_forall fun _ ↦ Q₀.score_nonneg ..) ha
  obtain ⟨W,T,he,ht⟩ := h.test
  have hh : ∀ᶠ i in R.l, G.pad < G.inside (T.atPt i) := by
    rw [he]
    exact (G.cin.continuousAt.tendsto.comp h.tend).eventually_const_lt hi
  have hu := hv.core ht (hv.deep ht hh)
  unfold Track.get at hu
  rw [he] at hu
  exact Kit.Survey.paid hu (Eventually.of_forall fun _ ↦ Q₀.score_nonneg ..) ha

theorem Anchor.WallCheck.extend (hw : Q₀.WallCheck g₀ r) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Steady g₀ r A) (D : Deck G r A) {K : Set X} (hK : IsCompact K) :
    ∃ m, Q₀.collarOn g₀ r K m := by
  suffices ∃ m, ∀ z : Fuel × ℝ × X, z.1.Meets g₀ m → 1 ≤ G.height z.2 →
      z.2 ∈ J G.top ×ˢ K → 0 < G.depth z.2 → |r z.2.2| ≤ (z.1.width m (G.height z.2))⁻¹ →
        Q₀.Paid m z.1 z.2 by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun p hp q ↦ hm (p,q) hp (G.height_one _)⟩
  apply restricted_test g₀ Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R y hh ht hg _ he
  let F := Prod.fst ∘ y
  let Z := Prod.snd ∘ y
  have ha : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold :=
    (ht.eventually (eventually_ge_atTop Q₀.threshold)).mono fun i hi ↦ (F i).relax (hg i) hi
  rcases hh.thin.split (fun i ↦ Z i ∈ J G.top ×ˢ K ∧ 0 < G.depth (Z i) ∧
      |r (Z i).2| ≤ (R.ρ i ^ i)⁻¹) with h|h
  · have hr : Rapid R (fun i ↦ r (Z i).2) := rapid_rising ht (h.mono fun _ hi ↦ hi.2.2)
    obtain ⟨q,hq,hz⟩ := hh.thin.compact (isCompact_Icc.prod hK) (h.mono fun _ hi ↦ hi.1)
    have := hh.thin.live
    have hq' : r q.2 = 0 := tendsto_nhds_unique (hf.reg.continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hz))
      hr.limit
    have hb : TrackProbe g₀ Q₀ r R F Z q := ⟨hh,ha,h.mono fun _ hi ↦ hi.1.1,
      h.mono fun _ hi ↦ hi.2.1,hr,hz,hq.1,by by_contra hn; exact (hf.outer _ hn).ne hq'⟩
    filter_upwards [hb.paid hB hv hw D ht] with i hi _ _ _
    rw [he] at hi; exact hi
  filter_upwards [h] with i hi hk hd hr
  apply (hi ⟨hk,hd,?_⟩).elim
  rw [he]; exact hr

namespace Anchor
theorem collarOn.protect (hc : Q₀.collarOn g₀ r B.D m) (V : Kit G r A n)
    (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Steady g₀ r A) :
    ∃ k : ℕ, ∀ p₀ : Fuel, p₀.Meets g₀ k → ∀ q, G.Active q → Near G r m p₀ q →
      ∀ y ∈ Select.cube (Key G r A), 1 ≤ p₀.width k (G.height q) * V.gain Q₀ p₀ k y q := by
  obtain ⟨b,hb⟩ := V.deck.threshold
  suffices ∃ k, ∀ z : Fuel × ℝ × X, z.1.Meets g₀ k → 1 ≤ G.height z.2 →
      G.Active z.2 → Near G r m z.1 z.2 → ∀ y ∈ Select.cube (Key G r A),
        1 ≤ z.1.width k (G.height z.2) * V.gain Q₀ z.1 k y z.2 by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun _ hi q ↦ hk (_,q) hi (G.height_one _)⟩
  apply restricted_test g₀ Prod.fst (fun z : Fuel × ℝ × X ↦ G.height z.2)
  intro R z hh ht hg _ he
  let F := Prod.fst ∘ z
  let Z := Prod.snd ∘ z
  have ha (j : ℕ) : ∀ᶠ i in R.l, (F i).Meets g₀ j :=
    (ht.eventually (eventually_ge_atTop j)).mono fun i hi ↦ (F i).relax (hg i) hi
  rcases hh.thin.split (fun i ↦ G.Active (Z i) ∧ Near G r m (F i) (Z i)) with h|h
  · obtain ⟨W,T,hz,hT⟩ := Q₀.checked_track (Z:=Z) hB hf hh (ha _)
      (h.mono fun _ hi ↦ ⟨hi.1,Front.current hi.1.2⟩)
    have hu : UnitAt W 0 (T.get (Q₀.score ∘ F)) := by
      unfold Track.get; rw [hz]
      apply UnitAt.lower W (hh.journey.poly.pow m)
      filter_upwards [ha m,h] with i hi hk
      exact hc _ hi (Z i) hk.1.1 hk.1.2 (by rw [abs_of_nonneg (hf.nonnegative hk.1.1.2)]; exact hk.2)
    have hr := (ha b).mono fun _ hi ↦ hb _ hi.1
    have hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i) := by
      rw [hz]
      exact h.mono fun _ hi ↦ Apron.inner _ _ _ hi.1.2 (hf.nonnegative hi.1.1.2)
    have hw : ∀ᶠ i in R.l, ∀ y ∈ Select.cube (Key G r A),
        1 ≤ R.ρ i ^ i * V.gain Q₀ (F i) i y (Z i) := by
      apply when_all hh.thin
      intro u h₀
      have hs := Kit.checked_preserve hB hf hv hT hr hp h₀ hu (.inl ht)
      unfold Track.get at hs
      rw [hz] at hs
      exact Kit.Survey.paid hs (Eventually.of_forall fun _ ↦ V.gain_nonneg ..) ht
    filter_upwards [hw] with i hi _ _ u hu
    have ht' := hi u hu
    rw [he] at ht'; exact ht'
  exact h.mono fun _ hi ha hn ↦ (hi ⟨ha,hn⟩).elim

end Anchor
namespace Kit.Renewal
def promote (s : V.Renewal g₀ Q₀ w) (k : ℕ) : V.Renewal g₀ Q₀ w where
  threshold := max s.threshold k
  power := s.power
  y := s.y
  chosen p hp := s.chosen _ (p.relax hp (le_max_left ..))
end Kit.Renewal
namespace Anchor

def FullCheck (g₀ : Fuel → Prop) (Q₀ : Anchor G) (r : X → ℝ) := Q₀.Guards g₀ r fun _ _ ↦ True

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem FullCheck.wall (h : Q₀.FullCheck g₀ r) : Q₀.WallCheck g₀ r :=
  fun ht he ↦ h ht (he.mono fun _ hi ↦ ⟨hi.1,trivial⟩)

theorem checked_first (D : Deck G r A) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Steady g₀ r A) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Steady g₀ r A ∧ Q.WallCheck g₀ r := by
  obtain ⟨u₀⟩ := D.wall.renew hB hv 0
  refine ⟨u₀.next,rfl,u₀.valid hB hf hv,?_⟩
  intro ι R W T F ht he
  apply u₀.controls hB hf hv ht
  filter_upwards [he] with i hi
  exact ⟨hi.1,fun _ ↦ hi.2,fun hn ↦ (hn rfl).elim⟩

theorem checked_second (D : Deck G r A) (hB : Admissible B) (hf : Factor B r)
    (hv : Q₀.Steady g₀ r A) (hw : Q₀.WallCheck g₀ r) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Steady g₀ r A ∧ Q.FullCheck g₀ r := by
  obtain ⟨m,hm⟩ := hw.extend hB hf hv D hB.2.1
  obtain ⟨k,hk⟩ := hm.protect (D.bulk m) hB hf hv
  obtain ⟨s⟩ := (D.bulk m).renew hB hv k
  let v := s.promote k
  refine ⟨v.next,rfl,v.valid hB hf hv,?_⟩
  intro ι R W T F ht he
  rcases ht.thin.split (fun i ↦ Near G r m (F i) (T.atPt i)) with ha|ha
  · apply UnitAt.lower W (ht.toRoute.price k)
    filter_upwards [ha,he,ht.valid] with i hi h₁ h₂
    exact hk _ ((F i).relax h₂ (le_max_right ..)) _ h₁.1 hi _ (v.chosen _ h₂).cube
  apply v.controls hB hf hv ht
  filter_upwards [ha,he] with i hi h₁
  exact ⟨h₁.1,fun h ↦ (Bool.false_ne_true h).elim,fun _ ↦ le_of_not_ge hi⟩

theorem restricted_selection (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Steady g₀ r A) :
    ∃ Q : Anchor G, Q.H = Q₀.H ∧ Q.Steady g₀ r A ∧ Q.FullCheck g₀ r := by
  obtain ⟨D⟩ := G.deck hB hf A
  obtain ⟨Q,he,hq,hw⟩ := checked_first D hB hf hv
  obtain ⟨U,hh,hu,hl⟩ := checked_second D hB hf hq hw
  exact ⟨U,hh.trans he,hu,hl⟩

end Anchor

end Rays

end RobustWave
