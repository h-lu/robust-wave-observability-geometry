module

public import Solution.SurveyControl

/-! One exponent suffices at every eligible point of every band in the finite cover. -/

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

def budget (p₀ : Fuel) (j m : ℕ) := p₀.width m (bandNo j)
def cost (p₀ : Fuel) (j m : ℕ) := Select.Budget.cost (budget p₀ j m)

theorem budget_pos (p₀ : Fuel) (j m : ℕ) : 0 < budget p₀ j m := p₀.width_pos (bandNo_one j) m
theorem cost_high (p₀ : Fuel) (j m : ℕ) : 10 ≤ cost p₀ j m :=
  Select.Budget.high (budget_pos p₀ j m).le

structure Permit (V : Kit G r A n) (Q₀ : Anchor G) (U : Depot G r A) (p₀ : Fuel)
    (e j m : ℕ) (q : ℝ × X) : Prop where
  small : ‖U.place V.mode q‖ ≤ cost p₀ j m
  measured : ∀ y ∈ Select.cube (Key G r A), Select.Budget.Test (budget p₀ j m)
    (V.data Q₀ U p₀ e j y) (U.place V.mode q)
  clear : Select.Control (cost p₀ j m) (V.readings Q₀ U p₀ e j (U.place V.mode q)) ∨
    ∀ y ∈ Select.cube (Key G r A), 1 ≤ budget p₀ j m * V.gain Q₀ p₀ e y q

def Issued (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e j m : ℕ) :=
  ∀ U ∈ V.deck.s, ∀ q, V.Eligible U p₀ j q → V.Permit Q₀ U p₀ e j m q

variable [IsManifold (Iₑ d) ∞ X] [T2Space X]

theorem Survey.permit (h : V.Survey Q₀ U R F t₁ Z) (hB : Admissible B)
    (hv : Q₀.Valid r A) (e : ℕ) (hu : U ∈ V.deck.s)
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

theorem issue (V : Kit G r A n) (hB : Admissible B) (hv : Q₀.Valid r A) (e : ℕ) :
    ∃ m : ℕ, ∀ p₀ : Fuel, p₀.Good m → ∀ j, V.Issued Q₀ p₀ e j m := by
  obtain ⟨k,hk⟩ := V.deck.threshold
  suffices ∃ m, ∀ x : Fuel × ℕ, x.1.Good m → 1 ≤ bandNo x.2 →
      V.Issued Q₀ x.1 e x.2 m by
    obtain ⟨m,hm⟩ := this
    exact ⟨m,fun _ hh j ↦ hm (_,j) hh (bandNo_one j)⟩
  apply power_test Prod.fst (fun x : Fuel × ℕ ↦ bandNo x.2)
  intro R y hh ht hg hd he
  have hr : ∀ᶠ i in R.l, V.deck.Ready (y i).1 :=
    (ht.eventually (eventually_ge_atTop k)).mono fun i hi ↦ hk _ ((y i).1.good_down (hg i) hi)
  have ha : ∀ᶠ i in R.l, (y i).1.Good Q₀.threshold :=
    (ht.eventually (eventually_ge_atTop Q₀.threshold)).mono fun i hi ↦
      (y i).1.good_down (hg i) hi
  unfold Issued
  apply V.deck.s.finite_toSet.eventually_all.mpr
  intro U hu
  apply when_all hh.thin
  intro Z hz
  have hs : V.Survey Q₀ U R (Prod.fst ∘ y) (Prod.snd ∘ y) Z := ⟨hh,hr,ha,hz⟩
  exact hs.permit hB hv e hu ht

end Kit

end Rays

end RobustWave
