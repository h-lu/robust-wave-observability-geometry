module

public import Solution.KitReading

/-! Uniform local first derivative estimates on the selection domain by testing all rapidly shrinking displacements. -/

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

theorem rates (e : ℕ) (hu : ∀ᶠ i in R.l, u i ∈ Select.cube (Key G r A))
    (hc : CloseBy R L₁ (U.place V.mode ∘ Z)) :
    let Y := fun i ↦ V.data Q₀ U (F i) e (t₁ i) (u i)
    Poly R (fun i ↦ ‖Y i (L₁ i)‖) ∧ (∀ᶠ i in R.l, DifferentiableAt ℝ (Y i) (L₁ i)) ∧
      Poly R (fun i ↦ ‖fderiv ℝ (Y i) (L₁ i)‖) := by
  obtain ⟨⟨v,hv'⟩,hc'⟩ := h.lifted hB hc
  obtain ⟨W,T,_,ht,ho,he,ha⟩ := Depot.shift_track hB h.pass h.good
    (h.eligible.mono fun _ hi ↦ ⟨hi.1,hi.2.1⟩) hc'
  have hf := approx hB U.C.factor hv ht h.ready (ha V.w) hu (fun _ ↦ e)
  exact Depot.data_rates hv ht ho (Poly.bdd (C:=1)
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

end Survey
end Kit

end Rays

end RobustWave
