module

public import Solution.FilteredTracks

/-! Local Lipschitz and control estimates for eligible bands with the availability condition. -/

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

namespace Kit
structure Visit (g₀ : Fuel → Prop) (V : Kit G r A n) (Q₀ : Anchor G) (U : Depot G r A) (R : Scale ι)
    (F : ι → Fuel) (t₁ : ι → ℕ) (Z : ι → ℝ × X) : Prop where
  pass : Passage R F (bandNo ∘ t₁)
  ready : ∀ᶠ i in R.l, V.deck.Ready (F i)
  good : ∀ᶠ i in R.l, (F i).Meets g₀ Q₀.threshold
  eligible : ∀ᶠ i in R.l, V.Eligible U (F i) (t₁ i) (Z i)

namespace Visit
variable {e₀ : ℕ} (h : V.Visit g₀ Q₀ U R F t₁ Z)
include h

theorem track (hB : Admissible B) : ∃ W : Weight R, ∃ T : Track d X W,
    T.atPt = Z ∧ Q₀.Checked g₀ r T F :=
  Q₀.checked_track hB U.C.factor h.pass h.good (h.eligible.mono fun _ hi ↦
    ⟨⟨hi.1,hi.2.1.band.1⟩,hi.2.1.band⟩)

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem lifted (hB : Admissible B)
    (hc : CloseBy R L₁ (U.place V.mode ∘ Z)) :
    (∃ v, Tendsto L₁ R.l (𝓝 v)) ∧
    CloseBy R (V.mode.up U.P ∘ L₁) (U.atChart ∘ Z) := by
  have he : ∀ᶠ i in R.l, Z i ∈ cylinder B (J G.top) ∧ U.Center (bandNo (t₁ i)) (Z i) := h.eligible.mono fun _ hi ↦ ⟨hi.1,hi.2.1⟩
  obtain ⟨q,_,_,_,ht⟩ := Depot.center_limit hB h.pass.thin he
  have hl : Tendsto (U.place V.mode ∘ Z) R.l (𝓝 (U.place V.mode q)) :=
    (V.mode.down_reg U.P).continuous.continuousAt.tendsto.comp ht
  refine ⟨⟨_,hc.tendsto hl⟩,Rapid.congr (hc.map hl (V.mode.up_reg U.P).contDiffAt) ?_⟩
  filter_upwards [h.eligible] with i hi
  exact congrArg (dist (V.mode.up U.P (L₁ i))) (V.mode.return_coord U.P hi.2.1.outer hi.2.2.1)

end Visit
end Kit

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

namespace Kit
namespace Visit
variable (h : V.Visit g₀ Q₀ U R F t₁ Z) (hB : Admissible B) (hv : Q₀.Steady g₀ r A)
    {α₀ : ι → ℕ}
include h hB hv

theorem rates (e : ℕ) (hu : ∀ᶠ i in R.l, u i ∈ Select.cube (Key G r A))
    (hc : CloseBy R L₁ (U.place V.mode ∘ Z)) :
    let Y := fun i ↦ V.data Q₀ U (F i) e (t₁ i) (u i)
    Poly R (fun i ↦ ‖Y i (L₁ i)‖) ∧ (∀ᶠ i in R.l, DifferentiableAt ℝ (Y i) (L₁ i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (Y i) (L₁ i)‖) := by
  obtain ⟨⟨v,hv'⟩,hc'⟩ := h.lifted hB hc
  obtain ⟨W,T,_,ht,ho,he,ha⟩ := Depot.shift_checked hB h.pass h.good
    (h.eligible.mono fun _ hi ↦ ⟨hi.1,hi.2.1⟩) hc'
  have hf := checked_approx hB U.C.factor hv ht h.ready (ha V.w) hu (fun _ ↦ e)
  exact Depot.checked_data_rates hv ht ho (Poly.bdd (C:=1)
    (Eventually.of_forall fun i ↦ V.length_le (F i) (t₁ i))) hf.field hv' he

theorem bounds (e : ℕ) (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, ∀ y ∈ Select.cube (Key G r A),
      Select.Budget.Test (R.ρ i ^ α₀ i) (V.data Q₀ U (F i) e (t₁ i) y)
        (U.place V.mode (Z i)) := by
  apply when_all h.pass.thin
  intro u hu
  have hh := (h.rates hB hv e hu (CloseBy.refl R (U.place V.mode ∘ Z))).1
  have hv₀ := below_rising hh ha
  simp only [Select.Budget.Test]
  apply Eventually.and (hv₀.mono fun _ hi ↦ (le_abs_self _).trans hi)
  apply when_all h.pass.thin
  intro v hd
  have hc : CloseBy R v (U.place V.mode ∘ Z) := by
    apply rapid_rising ha
    filter_upwards [hd,R.pos] with i hi hp
    have hs := pow_pos hp (α₀ i)
    rw [abs_of_nonneg dist_nonneg]
    rw [one_div] at hi
    exact hi.trans (inv_anti₀ hs (Select.Budget.ge hs.le))
  obtain ⟨_,h₁,h₂⟩ := h.rates hB hv e hu hc
  exact h₁.and ((below_rising h₂ ha).mono fun _ hi ↦ (le_abs_self _).trans hi)

theorem measures (e : ℕ) (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, ∀ y ∈ Select.cube (Key G r A),
      ‖V.mode.measure U.P (V.length (F i) (t₁ i)) ((Q₀.H (F i) (Z i))⁻¹)
        (V.trial Q₀ (F i) e y) (Z i)‖ ≤ R.ρ i ^ α₀ i := by
  filter_upwards [h.eligible,h.bounds hB hv e ha] with i hi ht y hy
  rw [←hi.data]
  exact (ht y hy).1

omit hB hv [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem fee_poly (e : ℕ) (hs : Poly R (fun i ↦ Q₀.H (F i) (Z i) / G.side (F i).l (Z i))) :
    Poly R (fun i ↦ V.fee Q₀ (F i) e (t₁ i) (Z i)) := by
  have hp := h.pass.journey.poly
  exact ((hp.pow V.w).pow 10).mul (((hp.pow e).mul (Poly.const R (exp 1))).mul hs)

theorem clear (e : ℕ) (hu : U ∈ V.deck.s) (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, Select.Control (Select.Budget.cost (R.ρ i ^ α₀ i))
        (V.readings Q₀ U (F i) e (t₁ i) (U.place V.mode (Z i))) ∨
      ∀ y ∈ Select.cube (Key G r A), 1 ≤ R.ρ i^α₀ i * V.gain Q₀ (F i) e y (Z i) := by
  obtain ⟨W,T,ht,hT⟩ := h.track hB
  by_cases hc : Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))
  · apply Eventually.mono _ fun _ hh ↦ Or.inr hh
    apply when_all h.pass.thin
    intro u h₀
    have hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i) := by
      rw [ht]
      exact h.eligible.mono fun _ hi ↦ Apron.inner G _ _ hi.2.1.band.1 hi.2.1.side
    have he := checked_deep hB U.C.factor hv hT h.ready hp h₀ (fun _ ↦ e) hc
    have hh : UnitAt W 0 (fun i ↦ V.gain Q₀ (F i) e (u i) (Z i)) := by
      unfold Track.get at he
      rwa [ht] at he
    exact Survey.paid hh (Eventually.of_forall fun _ ↦ V.gain_nonneg ..) ha
  have hs := hT.side_unit hc
  have hk := V.local_count hT.toJourney
  have hl := (hv.field hT).field.reg
  unfold Track.smooth at hl
  rw [ht] at hs hk hl
  filter_upwards [h.eligible,h.ready,hl,below_rising (h.fee_poly e hs) ha,below_rising hk ha,
    h.measures hB hv e ha,R.pos] with i hi hr hy he hn hm hp
  exact Or.inl (hi.control hu hr hy (pow_pos hp _).le ((le_abs_self _).trans he)
    ((le_abs_self _).trans hn) hm)

end Visit
end Kit

end Rays

end RobustWave
