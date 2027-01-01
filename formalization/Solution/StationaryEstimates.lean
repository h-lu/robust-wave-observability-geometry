module

public import Solution.StationaryAnchor

/-! Weighted bounds and the rapidly small wave defect for the stationary background. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Layer Rays Rays.Divide
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X]
  {hB : Admissible B} {p q : X}
local notation "V" => Vec (d+1)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
local notation "cₚ" => chartAt (Vec (d+1)) p
variable {f g u v R : Vec (d+1) → ℝ} {x y z : Vec (d+1)} {a b r : X → ℝ}
  {P : Model (d+1)} {k : ℕ}
open Lorentz.Repair Real Select
open scoped Classical
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Reg" => ContMDiff Iₛ Iᵣ ∞
variable {p₀ : Fuel} {b₀ η s t : ℝ} {L : ChartBlock B r}
  {C : Pencil (d+1)} {φ : X → ℝ} {O I : Set X} {q₀ q₁ : ℝ × X}
variable {P₀ : Plan B r}
open Packet
variable {ι : Type} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
variable {o : X} {E : Set (ℝ × X)} {G₀ : Front B b₀ E o True}
variable (D₀ : Layout G₀ r)


namespace Layout
variable (h : D₀.anchor.Checked D₀.P.Available r Z p₁)
include h

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem below : |Z.limit.1| < D₀.P.b :=
  (abs_le.mpr h.physical.1).trans_lt (D₀.margin.trans D₀.extent)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem apron : ∀ᶠ i in R₁.l,
    -((p₁ i).μ^D₀.chosen.m)⁻¹ ≤ r (Z.atPt i).2 := by
  filter_upwards [h.apron,h.depth] with i hi hd
  simpa only [Fuel.width,Fuel.scale,mul_one] using!
    hi.valid (J₀:=1) le_rfl (by linarith [Front.level_gt hd])

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem outer : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2 := by
  filter_upwards [h.apron,h.depth,h.large,R₁.pos] with i hi hd hl hp
  have ha := hi.shrink hd (show 2 ≤ D₀.anchor.width from D₀.chosen.wide)
  have hj := (Front.level_gt hd).le
  exact (neg_le_neg (inv_anti₀ hp hl)).trans (ha.valid hj (by simp only [Function.comp_apply]; linarith))

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem compatible (ha : ∀ᶠ i in R₁.l, D₀.C.a ≤ G₀.inside (Z.atPt i)) :
    Grade W 1 false (Z.get (D₀.P.weight ∘ p₁)) := by
  apply grade_mono (value_grade h.weighs)
  filter_upwards [ha] with i hi
  exact (abs_of_pos (D₀.P.weight_pos (p₁ i) (Z.atPt i))).le.trans
    ((D₀.compare _ hi).trans (le_abs_self _))

omit [T2Space X] in
theorem bump : Jets Z 1 false (D₀.base ∘ p₁) := by
  rcases h.thin.split (fun i ↦ D₀.C.a ≤ G₀.inside (Z.atPt i)) with ha|ha
  · have hc : Reg (fixed D₀.χ) := D₀.smooth.comp contMDiff_snd
    exact (Jets.fixed Z (Local.of_reg hc)).mul
      (weight_jets h.carrier (D₀.compatible h ha))
  apply (Jets.zero Z 1 false).congr
  filter_upwards [ha] with i hi
  filter_upwards [D₀.off _ (le_of_not_ge hi)] with z hz
  simp [base,hz]

omit [T2Space X] in
theorem weight_bound : Jets Z 1 false (D₀.anchor.H ∘ p₁) :=
  (h.toRoute.pool h.side).add (D₀.bump h)

theorem estimate :
    ApproxField B (fixed r) Z false (fun i ↦ (law (d+1) X).atMass (p₁ i).N)
      (D₀.anchor.field ∘ p₁) := by
  simp only [law_eval]
  rcases h.thin.split (fun i ↦ D₀.C.a ≤ G₀.inside (Z.atPt i)) with ha|ha
  · have hr := journey_rates h.toJourney (ha.mono fun _ hi ↦ D₀.C.level_le hi)
    exact D₀.chosen.approx hr (D₀.below h) h.physical.2 (D₀.outer h) h.carrier
      (D₀.compatible h ha) h.valid
  apply ApproxField.off
  filter_upwards [ha,h.valid] with i hi hp
  exact D₀.chosen.off hp (fun ho ↦ hi (D₀.on _ ho).1)

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem deep (ha : ∀ᶠ i in R₁.l, G₀.pad < G₀.inside (Z.atPt i)) :
    Grade W 1 true (fun i ↦ G₀.side (p₁ i).l (Z.atPt i)) := by
  apply Grade.quick
  apply h.toRoute.side_rapid.mono
  filter_upwards [ha,h.weighs,W.pos] with i hi he hp
  have hb := D₀.base_on (p₁ i) (D₀.large _ (D₀.C.small.trans hi).le)
  rw [weight,D₀.height_high hi.le,mul_zero,exp_zero] at hb
  change G₀.pool (p₁ i).l (Z.atPt i) + D₀.base (p₁ i) (Z.atPt i) = W.val i at he
  have hw := hb.symm.trans_le ((le_add_of_nonneg_left (G₀.pool_nonneg ..)).trans_eq he)
  rw [normalized,Pi.div_apply,Pi.pow_apply,zpow_one,abs_of_pos (div_pos (G₀.side_pos ..) hp)]
  exact (div_le_self (G₀.side_pos ..).le hw).trans (le_abs_self _)

end Layout

end Recovery.Compass.Plan

end RobustWave
