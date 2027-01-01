module

public import Solution.PulseDecay

/-! The positive core has exactly the quadratic background in its interior and an all-order negligible wave residual on the transition. -/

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

namespace Pulse
variable (P : Pulse G)


variable [IsManifold (Iₑ d) ∞ X] [T2Space X]
variable (hB : Admissible B) (hr : Factor B r)

def law := Core.law hB hr.fixed_reg (fun z ↦ (hr.positive_denom hB z).ne') P.regular

include hB hr
theorem field (ht : (P.start r).Test r T F) :
    ApproxField B (fixed r) T false (fun i ↦ (P.law hB hr).atMass (F i).N)
      (P.base r ∘ F) := by
  have hd : Local (d:=d) (fixed r) T.limit := Local.of_reg hr.fixed_reg
  have hn := (hr.positive_denom hB T.limit).ne'
  have hφ := Jets.scaled T (Grade.plain ht.mass W) (Local.of_reg P.regular)
  rcases ht.thin.split (fun i ↦ G.inside (T.atPt i) ≤ P.a) with ho|ho
  · apply ApproxField.off
    filter_upwards [ho] with i hi
    filter_upwards [P.off _ hi] with y hy
    simp [base,hy]
  rcases ht.thin.split (fun i ↦ G.inside (T.atPt i) ≤ 2*P.a) with hl|hl
  · apply ApproxField.negligible hB hd ((P.law hB hr).rates T ht.mass)
    have hs := P.small_seed hB hr ht (ho.mono fun _ h ↦ le_of_not_ge h) hl
    exact (Jets.fixed T (Local.of_reg P.smooth)).mul (Core.value_rates hB hd hn hφ hs)
  have hh : T.agrees (P.seed r ∘ F) (P.base r ∘ F) := by
    filter_upwards [hl] with i hi
    filter_upwards [P.on _ (le_of_not_ge hi)] with y hy
    simp [base,hy]
  have hw : Grade W 1 false (T.get (P.seed r ∘ F)) := by
    apply Grade.basic
    apply Poly.bdd (C:=1)
    filter_upwards [hh,ht.weighs,W.pos] with i hi he hp
    change G.pool (F i).l (T.atPt i) + P.base r (F i) (T.atPt i) = W.val i at he
    simp only [normalized,Pi.div_apply,zpow_one,Track.get,hi.eq_of_nhds]
    rw [Function.comp_apply,abs_of_nonneg (div_nonneg (P.base_nonneg ..) hp.le)]
    exact (div_le_one hp).mpr ((le_add_of_nonneg_left (G.pool_nonneg _ _)).trans_eq he)
  apply ApproxField.congr _ hh
  refine ⟨Core.value_rates hB hd hn hφ hw,(Jets.zero T 1 true).congr ?_⟩
  apply Eventually.of_forall
  intro i
  apply Eventually.of_forall
  intro z
  change (0:ℝ) = defect B (fixed r * Core.value B (fixed r) ((F i).N • P.φ))
    ((P.law hB hr).atMass (F i).N) z
  rw [law,Core.law_eval]
  exact (Core.exact hB (Local.of_reg hr.fixed_reg) (hr.positive_denom hB z).ne'
    ((Local.of_reg P.regular).smul _)).symm

theorem valid : (P.start r).Valid r (P.law hB hr) where
  weight ht := (ht.toRoute.pool ht.side).add (P.field hB hr ht).field
  field := P.field hB hr
  deep := P.deep hB hr
  core := P.lower

end Pulse

end Rays

end RobustWave
