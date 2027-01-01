module

public import Solution.MassSupply
public import Solution.ApproximateField

/-! A masked translated column has a polynomial quotient and a rapidly small full defect on the collar. -/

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


variable (Y : ∀ i, P₀.Note (p₁ i))
def remainder (i : ι) := defect B (fixed r * (Y i).f) (massField (p₁ i)) - (Y i).e

omit [T2Space X] in
theorem remainder_reg (i : ι) : Reg (remainder Y i) :=
  ((Lorentz.box_reg P₀.body (P₀.factor.fixed_reg.mul (Y i).reg)).sub
    (contMDiff_const.mul (P₀.factor.fixed_reg.mul (Y i).reg))).sub (Y i).smooth

omit [T2Space X] [IsManifold Iₘ ∞ X] in
theorem remainder_zero (i : ι) (z : ℝ × X) (hz : z.2 ∈ B.D) : remainder Y i z = 0 :=
  sub_eq_zero.mpr ((Y i).wall z hz)

variable (h : Rates R₁ p₁)
include h

omit [T2Space X] in
theorem Rates.part (ht : |Z.limit.1| < P₀.b) (hq : Z.limit.2 ∈ B.D) :
    Jets Z 0 false (fun i ↦ (Y i).f) := by
  obtain ⟨L,hL,hz⟩ := section_at P₀ ht hq
  apply unmask (hB:=P₀.body) h.thin P₀.factor (fun i ↦ (Y i).reg) (inside_section hz)
  filter_upwards [section_open.eventually_mem hz] with z hh T he
  exact h.wave Y hL (he.symm ▸ hh)

theorem Rates.residual (ht : |Z.limit.1| < P₀.b) (hq : Z.limit.2 ∈ B.D)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2)
    (hu : Poly R₁ (fun i ↦ (p₁ i).μ)) (hs : ∀ᶠ i in R₁.l, Slow (p₁ i)) :
    Jets Z 0 true (fun i ↦ defect B (fixed r * (Y i).f) (massField (p₁ i))) := by
  obtain ⟨L,hL,hz⟩ := section_at P₀ ht hq
  obtain ⟨S,hS,he⟩ := h.small hu hs
  let A : Weight S := ⟨fun _ ↦ 1,Eventually.of_forall fun _ ↦ zero_lt_one⟩
  have hh : Jets Z 0 true (remainder Y) := by
    apply exterior (hB:=P₀.body) (A:=A) he hS.thin P₀.factor (remainder_reg Y)
      (remainder_zero Y) (inside_section hz) _ hb
    filter_upwards [section_open.eventually_mem hz] with z hi T hh
    exact hS.defect_bound Y hL (hh.symm ▸ hi)
  apply (hh.add (h.source Y hL hz)).congr
  exact Eventually.of_forall fun i ↦ EventuallyEq.of_eq (sub_add_cancel ..)

end Recovery.Compass.Plan

end RobustWave
