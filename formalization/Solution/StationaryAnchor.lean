module

public import Solution.StationaryLayout

/-! A stationary seed with an exponential central weight and a quadratic mass law. -/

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
variable {ι : Type*} {R₁ : Scale ι} {W : Weight R₁} {Z : Track (d+1) X W}
  {F G : Family ι X} {p₁ : ι → Fuel} {c : Bool}
  {u₁ : ι → ℝ} {e₁ : ℤ}
variable [T2Space X]
variable {o : X} {E : Set (ℝ × X)} {G₀ : Front B b₀ E o True}
variable (D₀ : Layout G₀ r)


def law (d : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Vec d) X] : MassLaw d X :=
  ⟨1,0,1,contMDiff_const,contMDiff_const,contMDiff_const⟩

omit [T2Space X] [IsManifold Iₘ ∞ X] [MeasurableSpace X] in
theorem law_eval (p₀ : Fuel) : (law (d+1) X).atMass p₀.N = massField p₀ := by
  ext
  simp [law,MassLaw.atMass,massField,add_comm]

namespace Layout

def base (p : Fuel) := fixed D₀.χ * D₀.P.weight p

omit [T2Space X] [IsManifold Iₘ ∞ X]

theorem base_nonneg (p : Fuel) (z : ℝ × X) : 0 ≤ D₀.base p z :=
  mul_nonneg (D₀.range _).1 (D₀.P.weight_pos ..).le

def anchor : Anchor G₀ where
  H p := G₀.pool p.l + D₀.base p
  field := D₀.chosen.field
  threshold := D₀.chosen.m
  width := D₀.chosen.m
  major p z hd := (Front.side_pool hd _).trans (le_add_of_nonneg_right (D₀.base_nonneg p z))

theorem fades : D₀.anchor.Fades := by
  refine ⟨D₀.C.a,D₀.C.pos,?_⟩
  intro p z h
  have he := (D₀.off z ((G₀.major z).trans h)).eq_of_nhds
  simp only [anchor,Pi.add_apply,base,Pi.mul_apply,he,Pi.zero_apply,zero_mul,add_zero]

theorem height_low (hz : G₀.inside q₀ ≤ 2*D₀.C.a) :
    D₀.P.φ q₀.2 = -((1+D₀.C.a⁻¹)^2+1) := by
  rw [D₀.height]
  exact (D₀.C.low _ ((G₀.steady trivial q₀.1 q₀.2).symm.le.trans hz)).eq_of_nhds

theorem height_high (hz : G₀.pad ≤ G₀.inside q₀) : D₀.P.φ q₀.2 = 0 := by
  rw [D₀.height]
  exact (D₀.C.high _ (hz.trans_eq (G₀.steady trivial q₀.1 q₀.2))).eq_of_nhds

theorem side (p : Fuel) (hl : D₀.C.a ≤ G₀.inside q₀)
    (hh : G₀.inside q₀ ≤ 2*D₀.C.a) : D₀.P.weight p q₀ ≤ G₀.side p.l q₀ := by
  change exp (p.l * D₀.P.φ q₀.2) ≤ exp (-p.l * G₀.level q₀^2)
  rw [D₀.height_low hh,exp_le_exp]
  have hp := Front.level_gt (D₀.C.pos.trans_le (hl.trans (G₀.major q₀)))
  have he := pow_le_pow_left₀ (zero_le_one.trans hp.le) (D₀.C.level_le hl) 2
  linarith [mul_le_mul_of_nonneg_left he p.lpos.le,p.lpos]

theorem base_on (p : Fuel) (hz : q₀.2 ∈ D₀.P.O) : D₀.base p q₀ = D₀.P.weight p q₀ := by
  rw [base,Pi.mul_apply,fixed,(D₀.on q₀ hz).2,one_mul]

theorem compare (p : Fuel) (hl : D₀.C.a ≤ G₀.inside q₀) :
    D₀.P.weight p q₀ ≤ D₀.anchor.H p q₀ := by
  rcases le_total (G₀.inside q₀) (2*D₀.C.a) with hh|hh
  · exact (D₀.side p hl hh).trans (D₀.anchor.major _ _
      (D₀.C.pos.trans_le (hl.trans (G₀.major q₀))))
  exact (D₀.base_on p (D₀.large q₀ hh)).symm.trans_le
    (le_add_of_nonneg_left (G₀.pool_nonneg ..))

theorem bump_small (p : Fuel) (hh : G₀.inside q₀ ≤ 2*D₀.C.a) :
    D₀.base p q₀ ≤ G₀.side p.l q₀ := by
  rcases le_total D₀.C.a (G₀.inside q₀) with hl|hl
  · exact (mul_le_of_le_one_left (D₀.P.weight_pos ..).le (D₀.range q₀.2).2).trans (D₀.side p hl hh)
  rw [base,Pi.mul_apply,(D₀.off q₀ hl).eq_of_nhds,Pi.zero_apply,zero_mul]
  exact (G₀.side_pos ..).le

end Layout

end Recovery.Compass.Plan

end RobustWave
