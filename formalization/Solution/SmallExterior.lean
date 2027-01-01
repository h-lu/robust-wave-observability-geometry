module

public import Solution.LocalRepresentation

/-! Rapid all-order bounds for families that vanish on the body and grow only at a slower scale. -/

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


variable {S : Scale ι} {A : Weight S}
omit [T2Space X]
include hB in
theorem exterior (hs : Slower S R₁) (ht : Thin S) (hr : Factor B r)
    (hf : ∀ i, Reg (F i)) (he : ∀ i, ∀ z : ℝ × X, z.2 ∈ B.D → F i z = 0)
    (hq : Z.limit.2 ∈ (cₚ).source)
    (hh : ∀ᶠ y in 𝓝 Z.limit, ∀ Z : Track (d+1) X A, Z.limit = y → Jets Z 0 false F)
    (hb : ∀ᶠ i in R₁.l, -(R₁.ρ i)⁻¹ ≤ r (Z.atPt i).2) :
    Jets Z 0 true F := by
  obtain ⟨R,hR⟩ := hr.profile ((cₚ).map_source hq)
  have hm := local_mild hf hq A hh
  have ha : ∀ᶠ y in 𝓝 (coord (d:=d+1) p Z.limit), fixed R y = fixed r (decode p y) :=
    by filter_upwards [continuousAt_snd.eventually hR.eq] with y hy;exact hy
  have hz : InsideZero (fixed R) (coord (d:=d+1) p Z.limit) (fun i ↦ localField p (F i)) := by
    filter_upwards [ha] with z hz hp i
    apply he
    by_contra hn
    exact (hr.outer _ hn).not_ge ((hz ▸ hp : 0 < fixed r (decode p z)).le)
  apply Jets.unChart (hp:=hq)
  apply hz.jets hm ht (hR.regular hB hr Z.limit.1) (hR.reg.comp contDiff_snd) hs
  filter_upwards [(Z.chart hq).tend.eventually ha,Z.tend.eventually (Lorentz.Repair.patch hq),hb]
    with i hi he hh
  change _ ≤ fixed R ((Z.chart hq).atPt i)
  rw [hi]
  change _ ≤ fixed r (decode (d:=d+1) p (coord p (Z.atPt i)))
  rw [decode_coord he]
  exact hh

end Recovery.Compass.Plan

end RobustWave
