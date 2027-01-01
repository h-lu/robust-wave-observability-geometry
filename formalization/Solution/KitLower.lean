module

public import Solution.KitSelection
public import Solution.CoefficientBounds

/-! Transfer the selected estimates in parameter space to the physical four-generator lower bound. -/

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

variable (hB : Admissible B) (hv : Q₀.Valid r A) (ht : Q₀.Test r T F)
    (hc : ∀ᶠ i in R.l, V.Chosen Q₀ (F i) w m (u i))
include hB hv ht hc

theorem eligible_lower (hU : U ∈ V.deck.s)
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
  have hw := approx hB U.C.factor hv ht (hc.mono fun _ hi ↦ hi.ready) ha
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

theorem fixed_member {I : Type*} {s : Finset I} {P : ι → I → Prop}
    (ht : Thin R) (hs : ∀ᶠ i in R.l, ∃ x ∈ s, P i x) :
    ∃ x ∈ s, ∀ᶠ i in R.l, P i x := by
  by_contra! hn
  have hh := s.finite_toSet.eventually_all.mpr fun x hx ↦
    (ht.split (fun i ↦ P i x)).resolve_left (by simpa using hn x hx)
  have := ht.live
  obtain ⟨_,⟨x,hx,he⟩,hi⟩ := (hs.and hh).exists
  exact hi x hx he

end Rays

end RobustWave
