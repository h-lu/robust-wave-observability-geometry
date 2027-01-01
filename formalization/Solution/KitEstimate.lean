module

public import Solution.KitAtom

/-! The full side field is an approximate real Dirichlet wave on every positive-depth test, uniformly in its bounded coefficients. -/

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
variable {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d X W}
  {D L M N : ι → ℝ} {c : Bool} {e : ℤ}
open Divide Optics Waves
open scoped Classical
open Select (ColumnIndex)
variable {r : X → ℝ} {A : MassLaw d X} {f : ℝ × X → ℝ}
  {z z₁ z₂ : Site d} {n m w : ℕ} {J₀ : ℝ} {p₀ : Fuel} {q₀ q₁ : ℝ × X}

namespace Kit
variable (V : Kit G r A n) {U : Depot G r A} {F : ι → Fuel} {Z : ι → ℝ × X} {a₀ : ℕ}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
  {t₀ : ℕ} {x₀ : Key G r A} {u₁ : Coeff G r A}
open Packet
variable {t₁ : ι → ℕ} {Y : ι → Key G r A} {B₀ : ι → ℕ} {c₀ : Bool}
  {U₀ : ι → Coeff G r A}


variable {V}

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem coeff_poly (hu : ∀ᶠ i in R.l, U₀ i ∈ Select.cube (Key G r A))
    (Y : ι → Key G r A) : Poly R (fun i ↦ U₀ i (Y i)) := by
  apply Poly.bdd (C:=1)
  filter_upwards [hu] with i hi
  rw [abs_of_nonneg (show 0 ≤ U₀ i (Y i) from hi.1 _)]
  exact hi.2 _

theorem estimate (hB : Admissible B) (hf : Factor B r)
    (ht : Route G T F) (hr : ∀ᶠ i in R.l, V.deck.Ready (F i))
    (hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i))
    (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
    (ha : c₀ = true → Tendsto B₀ R.l atTop)
    (hu : ∀ᶠ i in R.l, U₀ i ∈ Select.cube (Key G r A)) :
    ApproxField B (fixed r) T (c₀ || c) (fun i ↦ A.atMass (F i).N)
      (fun i ↦ V.waves (F i) (B₀ i) (U₀ i)) := by
  have hl : Local (d:=d) (fixed r) T.limit := Local.of_reg hf.fixed_reg
  refine (ApproxField.varying (B:=B) (T:=T) (V₀:=fun i ↦ A.atMass (F i).N) (c₁:=c₀ || c)
    (Y:=fun i x ↦ U₀ i x • V.atom (F i) (B₀ i) x)
    ht.thin hl (V.local_count ht.toJourney) ?_).congr ?_
  · intro Y hY
    exact (atom_approx ht hr hp hg ha hB hY).scale hl (coeff_poly hu Y)
  filter_upwards [hr,ht.depth] with i hi hd
  exact (expansion hi hd _ _).symm

theorem base_estimate (hB : Admissible B) (hf : Factor B r)
    (ht : Route G T F) (hr : ∀ᶠ i in R.l, V.deck.Ready (F i))
    (hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i))
    (hg : Grade W 1 c (fun i ↦ G.side (F i).l (T.atPt i)))
    (hu : ∀ᶠ i in R.l, U₀ i ∈ Select.cube (Key G r A)) :
    ApproxField B (fixed r) T c (fun i ↦ A.atMass (F i).N)
      (fun i ↦ V.waves (F i) (B₀ i) (U₀ i)) := by
  simpa only [Bool.false_or] using estimate (c₀:=false) (B₀:=B₀) hB hf ht hr hp hg
    (fun h ↦ by cases h) hu


end Kit

end Rays

end RobustWave
