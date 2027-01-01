module

public import Solution.AnchorShift

/-! Adding one mesh family preserves the interior estimates. A sufficiently small family also preserves an existing physical lower bound. -/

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

def trial (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e : ℕ) (y : Coeff G r A) :=
  Q₀.field p₀ + V.waves p₀ e y

def gain (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e : ℕ) (y : Coeff G r A) :=
  size B (V.trial Q₀ p₀ e y) (Q₀.H p₀)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem trial_zero (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e : ℕ) :
    V.trial Q₀ p₀ e 0 = Q₀.field p₀ := by rw [trial,waves_zero,add_zero]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem gain_nonneg (V : Kit G r A n) (Q₀ : Anchor G) (p₀ : Fuel) (e : ℕ)
    (y : Coeff G r A) (q : ℝ × X) : 0 ≤ V.gain Q₀ p₀ e y q := by
  simp only [gain,size,Pi.add_apply,Pi.pow_apply]; positivity

theorem affine (ht : V.deck.Ready p₀) (hq : 0 < G.depth q)
    (Q₀ : Anchor G) (e : ℕ) (y : Coeff G r A) :
    V.trial Q₀ p₀ e y =ᶠ[𝓝 q] V.trial Q₀ p₀ e 0 +
      ∑ x ∈ V.keys p₀ (cutoff G q), y x • V.atom p₀ e x := by
  rw [trial_zero]
  exact (EventuallyEq.refl _ _).add (expansion ht hq e y)

variable (hB : Admissible B) (hf : Factor B r) (hv : Q₀.Valid r A)
  (ht : Q₀.Test r T F) (hr : ∀ᶠ i in R.l, V.deck.Ready (F i))
  (hp : ∀ᶠ i in R.l, Apron G r (F i) V.w (T.atPt i))
  (hu : ∀ᶠ i in R.l, u i ∈ Select.cube (Key G r A))
include hB hf hv ht hr hp hu

theorem approx (t₁ : ι → ℕ) :
    ApproxField B (fixed r) T false (fun i ↦ A.atMass (F i).N)
      (fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i)) :=
  (hv.field ht).add (base_estimate (B₀:=t₁) hB hf ht.toRoute hr hp ht.side hu)
    (Local.of_reg hf.fixed_reg)

theorem preserve (hg : UnitAt W 0 (T.get (Q₀.score ∘ F)))
    (ha : Tendsto t₁ R.l atTop ∨ Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) (t₁ i) (u i)) := by
  apply stable_four (H:=fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i))
    (hv.field ht).field _ (hv.weight ht) (T.weigh ht.weighs) hB hg
  rw [show (fun i ↦ V.trial Q₀ (F i) (t₁ i) (u i)) - (Q₀.field ∘ F) =
      (fun i ↦ V.waves (F i) (t₁ i) (u i)) by funext i; exact add_sub_cancel_left ..]
  rcases ha with ha|ha
  · exact (estimate (B₀:=t₁) (c₀:=true) hB hf ht.toRoute hr hp ht.side (fun _ ↦ ha) hu).field
  exact (base_estimate (B₀:=t₁) hB hf ht.toRoute hr hp ha hu).field

theorem deep (t₁ : ι → ℕ) (hg : Grade W 1 true (fun i ↦ G.side (F i).l (T.atPt i))) :
    UnitAt W 0 (T.get fun i ↦ V.gain Q₀ (F i) (t₁ i) (u i)) :=
  preserve hB hf hv ht hr hp hu (hv.core ht hg) (.inr hg)

end Kit

end Rays

end RobustWave
