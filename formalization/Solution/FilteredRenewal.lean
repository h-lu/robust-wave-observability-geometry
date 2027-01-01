module

public import Solution.FilteredVisit

/-! Band selection and the resulting admissible update for an allowed parameter. -/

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

namespace Kit

theorem Visit.permit (h : V.Visit g₀ Q₀ U R F t₁ Z) (hB : Admissible B)
    (hv : Q₀.Steady g₀ r A) (e : ℕ) (hu : U ∈ V.deck.s)
    {α₀ : ι → ℕ} (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, V.Permit Q₀ U (F i) e (t₁ i) (α₀ i) (Z i) := by
  have hp : Poly R (fun i ↦ ‖U.place V.mode (Z i)‖) := by
    apply Poly.bdd (C:=sSup ((fun z ↦ ‖V.mode.down U.P z‖) '' closedBall U.C.o U.P.rad))
    filter_upwards [h.eligible] with i hi
    rw [abs_of_nonneg (norm_nonneg _)]
    exact U.chart_bound hi.2.1.outer V.mode
  filter_upwards [h.bounds hB hv e ha,h.clear hB hv e hu ha,below_rising hp ha,h.pass.scale]
    with i hi hh hk he
  rw [he] at hi hh hk
  exact ⟨((le_abs_self _).trans hk).trans (Select.Budget.ge (budget_pos ..).le),hi,hh⟩

theorem restricted_issue (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Steady g₀ r A) (e : ℕ) :
    ∃ m : ℕ, ∀ p₀ : Fuel, p₀.Meets g₀ m → ∀ j, V.Issued Q₀ p₀ e j m := by
  obtain ⟨k,hk⟩ := V.deck.threshold
  suffices ∃ m, ∀ x : Fuel × ℕ, x.1.Meets g₀ m → 1 ≤ bandNo x.2 →
      V.Issued Q₀ x.1 e x.2 m by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun _ hh j ↦ hm (_,j) hh (bandNo_one j)⟩
  apply restricted_test g₀ Prod.fst (fun x : Fuel × ℕ ↦ bandNo x.2)
  intro R y hh ht hg hd he
  have hr : ∀ᶠ i in R.l, V.deck.Ready (y i).1 :=
    (ht.eventually (eventually_ge_atTop k)).mono fun i hi ↦ hk _ ((y i).1.good_down (hg i).1 hi)
  have ha : ∀ᶠ i in R.l, (y i).1.Meets g₀ Q₀.threshold :=
    (ht.eventually (eventually_ge_atTop Q₀.threshold)).mono fun i hi ↦
      (y i).1.relax (hg i) hi
  unfold Issued
  apply V.deck.s.finite_toSet.eventually_all.mpr
  intro U hu
  apply when_all hh.thin
  intro Z hz
  have hs : V.Visit g₀ Q₀ U R (Prod.fst ∘ y) (Prod.snd ∘ y) Z := ⟨hh,hr,ha,hz⟩
  exact hs.permit hB hv e hu ht

end Kit

namespace Kit
theorem restricted_select
    (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Steady g₀ r A) (e : ℕ) :
    ∃ k m : ℕ, ∃ y : Fuel → Coeff G r A, ∀ p₀ : Fuel, p₀.Meets g₀ k → V.Chosen Q₀ p₀ e m (y p₀) := by
  obtain ⟨m,hm⟩ := V.restricted_issue hB hv e
  obtain ⟨a,ha⟩ := V.deck.threshold
  let k := max m (max a Q₀.threshold)
  have hh (p₀ : Fuel) : ∃ y, p₀.Meets g₀ k → V.Chosen Q₀ p₀ e m y := by
    by_cases hg : p₀.Meets g₀ k
    · obtain ⟨y,hy⟩ := choose (p₀.good_down hg.1 (show Q₀.threshold ≤ k by unfold k; omega))
        (ha p₀ (p₀.good_down hg.1 (by unfold k; omega))) (hm p₀ (p₀.relax hg (by unfold k; omega)))
      exact ⟨y,fun _ ↦ hy⟩
    exact ⟨0,fun h ↦ (hg h).elim⟩
  choose y hy using hh
  exact ⟨k,m,y,hy⟩

end Kit

namespace Kit

variable (hB : Admissible B) (hv : Q₀.Steady g₀ r A) (ht : Q₀.Checked g₀ r T F)
    (hc : ∀ᶠ i in R.l, V.Chosen Q₀ (F i) w m (u i))
include hB hv ht hc

theorem checked_eligible_lower (hU : U ∈ V.deck.s)
    (he : ∀ᶠ i in R.l, V.Eligible U (F i) (t₁ i) (T.atPt i)) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) w (u i)) := by
  have hj : Poly R (bandNo ∘ t₁) := by
    apply ht.band.mono
    filter_upwards [he] with i hi
    rw [Function.comp_apply,abs_of_pos (bandNo_pos _)]
    exact hi.2.1.band.2.2.1.trans (le_abs_self _)
  have hp : Poly R (fun i ↦ budget (F i) (t₁ i) m) := (ht.carrier.mul hj).pow m
  have hk : Poly R (fun i ↦ cost (F i) (t₁ i) m) :=
    ((Poly.const R 30).add ((Poly.const R 30).mul hp)).add
      ((Poly.const R 4).mul (hp.pow 2))
  have ha : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i) :=
    he.mono fun _ hi ↦ Apron.inner _ _ _ hi.2.1.band.1 hi.2.1.side
  have hw := checked_approx hB U.C.factor hv ht (hc.mono fun _ hi ↦ hi.ready) ha
    (hc.mono fun _ hi ↦ hi.cube) (fun _ ↦ w)
  have hs := (hc.and he).mono fun _ hi ↦ hi.1.win U hU _ _ hi.2
  rcases ht.thin.or hs with h₁|h₂
  · have hl : Poly R (fun i ↦ V.length (F i) (t₁ i)) :=
      Poly.bdd (C:=1) (Eventually.of_forall fun _ ↦ V.length_le _ _)
    apply V.mode.recover hB ht.thin (P:=U.P) (he.mono fun _ hi ↦ hi.2.1.outer)
      hl ht.weighs (he.mono fun _ hi ↦ hi.2.2.1) hw
    apply Select.unit_of_cutoff n hk (V.inv_portion hj)
    filter_upwards [h₁,he] with i hi hi'
    refine ⟨cost_high ..,(V.portion_mem _).1,?_⟩
    rwa [readings,hi'.data] at hi
  exact UnitAt.lower W hp h₂

end Kit
namespace Kit

theorem checked_lower (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Steady g₀ r A) (ht : Q₀.Checked g₀ r T F)
    (hc : ∀ᶠ i in R.l, V.Chosen Q₀ (F i) w m (u i))
    (he : ∀ᶠ i in R.l, G.Active (T.atPt i) ∧ V.Target (F i) (T.atPt i)) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) w (u i)) := by
  rcases ht.thin.split (fun i ↦ G.inside (T.atPt i) ≤ G.pad) with hi|hi
  · have hh : ∀ᶠ i in R.l, ∃ U ∈ V.deck.s, V.Eligible U (F i) (G.index (T.atPt i)) (T.atPt i) := by
      filter_upwards [hi,he] with i hi he
      obtain ⟨U,hU,hq,hf'⟩ := V.deck.covers _ he.1.1 he.1.2.le hi
      exact ⟨U,hU,he.1.1,⟨hq,hf',hf.nonnegative he.1.1.2,Front.current he.1.2⟩,he.2⟩
    obtain ⟨U,hU,h'⟩ := fixed_member ht.thin hh
    exact checked_eligible_lower (t₁:=G.index ∘ T.atPt) hB hv ht hc hU h'
  exact checked_deep hB hf hv ht (hc.mono fun _ h ↦ h.ready)
    (he.mono fun _ h ↦ Apron.inner _ _ _ h.1.2 (hf.nonnegative h.1.1.2))
    (hc.mono fun _ h ↦ h.cube) (fun _ ↦ w) (hv.deep ht (hi.mono fun _ h ↦ lt_of_not_ge h))

structure Renewal (g₀ : Fuel → Prop) (V : Kit G r A n) (Q₀ : Anchor G) (e : ℕ) where
  threshold : ℕ
  power : ℕ
  y : Fuel → Coeff G r A
  chosen : ∀ p₀ : Fuel, p₀.Meets g₀ threshold → V.Chosen Q₀ p₀ e power (y p₀)

theorem renew (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Steady g₀ r A) (e : ℕ) :
    Nonempty (V.Renewal g₀ Q₀ e) := by
  obtain ⟨k,m,y,hy⟩ := V.restricted_select hB hv e
  exact ⟨⟨k,m,y,hy⟩⟩

namespace Renewal
variable (u₀ : V.Renewal g₀ Q₀ w)

def next : Anchor G where
  H := Q₀.H
  field p₀ := V.trial Q₀ p₀ w (u₀.y p₀)
  threshold := u₀.threshold
  width := max Q₀.width V.w
  major := Q₀.major

omit [IsManifold (Iₑ d) ∞ X] [T2Space X]
theorem tests (ht : u₀.next.Checked g₀ r T F) :
    Q₀.Checked g₀ r T F ∧ (∀ᶠ i in R.l, V.Chosen Q₀ (F i) w u₀.power (u₀.y (F i))) ∧
    (∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i)) := by
  have hh := ht.valid.mono fun i hi ↦ u₀.chosen (F i) hi
  exact ⟨⟨ht.toRoute,ht.physical,(hh.and ht.valid).mono fun _ h ↦ ⟨h.1.good,h.2.2⟩,
    (ht.apron.and ht.depth).mono fun _ hi ↦ hi.1.shrink hi.2 (le_max_left ..),ht.weighs⟩,hh,
    (ht.apron.and ht.depth).mono fun _ hi ↦ hi.1.shrink hi.2 (le_max_right ..)⟩

end Renewal
end Kit

end Rays

end RobustWave
