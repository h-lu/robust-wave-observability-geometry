module

public import Solution.WeightComparison

/-! Verification of all background hypotheses with the selected central field. -/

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
    (hs : Grade W 1 true (fun i ↦ G₀.side (p₁ i).l (Z.atPt i)))
include h hs

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem core_region : ∀ᶠ i in R₁.l, Z.atPt i ∈ J D₀.s ×ˢ D₀.K := by
  have := h.thin.live
  have hc : 2*D₀.C.a ≤ G₀.inside Z.limit :=
    ge_of_tendsto (G₀.cin.continuousAt.tendsto.comp Z.tend)
      ((D₀.central h hs).mono fun _ hi ↦ hi.1.le)
  rw [G₀.steady trivial Z.limit.1 Z.limit.2] at hc
  have ht : |Z.limit.1| < D₀.s := (abs_le.mpr h.physical.1).trans_lt D₀.margin
  exact (Z.tend.fst_nhds.eventually (Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)).and
    (Z.tend.snd_nhds.eventually (D₀.core _ h.physical.2 hc))

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem nonsingular : UnitAt W 0 (Z.get (D₀.anchor.score ∘ p₁)) := by
  apply UnitAt.lower W ((h.carrier.pow D₀.chosen.m).mul (Poly.const R₁ 256))
  filter_upwards [D₀.central h hs,D₀.core_region h hs,D₀.apron h,h.valid,h.depth]
    with i hc hk ha hp hd
  have hh := D₀.chosen.paid (p₁ i) hp (Z.atPt i) hk ha
  rw [Pi.mul_apply,Pi.pow_apply,mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (compare_size (D₀.P.weight_pos ..) (D₀.anchor.pos _ hd) hc.2)
    (pow_nonneg (p₁ i).pos.le _))

omit h hs in
theorem steady : D₀.anchor.Steady D₀.P.Available r (law (d+1) X) where
  weight := D₀.weight_bound
  field := D₀.estimate
  deep := D₀.deep
  core := D₀.nonsingular

end Layout

end Recovery.Compass.Plan

end RobustWave
