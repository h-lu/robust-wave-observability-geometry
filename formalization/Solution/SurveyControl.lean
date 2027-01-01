module

public import Solution.EligibleControl

/-! For an arbitrarily large power either the local family is controllable or every coefficient vector already has a physical lower bound. -/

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

namespace Kit
namespace Survey
variable (h : V.Survey Q₀ U R F t₁ Z) (hB : Admissible B) (hv : Q₀.Valid r A)
    {α₀ : ι → ℕ}
include h hB hv

omit h hB hv [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem paid (hf : UnitAt W 0 D) (hd : ∀ᶠ i in R.l, 0 ≤ D i)
    (ha : Tendsto α₀ R.l atTop) :
    ∀ᶠ i in R.l, 1 ≤ R.ρ i^α₀ i * D i := by
  have hp : Poly R D⁻¹ := by simpa using hf.2
  filter_upwards [hf.1,hd,below_rising hp ha] with i hn hi he
  apply le_trans _ (mul_le_mul_of_nonneg_right he hi)
  rw [Pi.inv_apply,abs_of_nonneg (inv_nonneg.mpr hi),inv_mul_cancel₀ hn]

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
    have he := deep hB U.C.factor hv hT h.ready hp h₀ (fun _ ↦ e) hc
    have hh : UnitAt W 0 (fun i ↦ V.gain Q₀ (F i) e (u i) (Z i)) := by
      unfold Track.get at he
      rwa [ht] at he
    exact paid hh (Eventually.of_forall fun _ ↦ V.gain_nonneg ..) ha
  have hs := hT.side_unit hc
  have hk := V.local_count hT.toJourney
  have hl := (hv.field hT).field.reg
  unfold Track.smooth at hl
  rw [ht] at hs hk hl
  filter_upwards [h.eligible,h.ready,hl,below_rising (h.fee_poly e hs) ha,below_rising hk ha,
    h.measures hB hv e ha,R.pos] with i hi hr hy he hn hm hp
  exact Or.inl (hi.control hu hr hy (pow_pos hp _).le ((le_abs_self _).trans he)
    ((le_abs_self _).trans hn) hm)

end Survey
end Kit

end Rays

end RobustWave
