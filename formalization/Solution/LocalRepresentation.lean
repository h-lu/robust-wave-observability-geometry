module

public import Solution.ExteriorDecay

/-! Uniform local representatives of moderate families on the body and division of their wall trace. -/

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


omit [T2Space X]

omit [MeasurableSpace X] in
theorem local_mild (hf : ∀ i, Reg (F i)) (hq : q₀.2 ∈ (cₚ).source)
    (W : Weight R₁)
    (h : ∀ᶠ y in 𝓝 q₀, ∀ Z : Track (d+1) X W, Z.limit = y → Jets Z 0 false F) :
    Mild W (coord (d:=d+1) p q₀) (fun i ↦ localField p (F i)) := by
  have hx := (cₚ).map_source hq
  have ht := (decode_regular (z:=coord (d:=d+1) p q₀) hx).continuousAt.tendsto
  rw [decode_coord hq] at ht
  apply mild_of_tracks
  filter_upwards [ht.eventually h,target_near (z:=coord (d:=d+1) p q₀) hx] with z hz hv
  refine ⟨fun i ↦ local_regular hv (hf i _),fun Z he ↦ ?_⟩
  have hu := decode_map (x:=Z.limit) (p:=p) (he.symm ▸ hv)
  exact Jets.compose hu (hz (Z.map (decode p) hu) (congrArg (decode p) he))

omit [MeasurableSpace X] in
theorem local_regular_family (hf : ∀ i, Reg (F i)) (hq : q₀.2 ∈ (cₚ).source) :
    ∀ᶠ z in 𝓝 (coord (d:=d+1) p q₀), ∀ i, ContinuousAt (localField p (F i)) z :=
  (target_near (z:=coord (d:=d+1) p q₀) ((cₚ).map_source hq)).mono fun _ h i ↦
    (local_regular h (hf i _)).continuousAt

include hB in
theorem unmask (ht : Thin R₁) (hr : Factor B r)
    (hf : ∀ i, Reg (F i)) (hq : Z.limit.2 ∈ (cₚ).source)
    (h : ∀ᶠ y in 𝓝 Z.limit, ∀ Z : Track (d+1) X W, Z.limit = y →
      Jets Z 0 false (fun i ↦ fixed r * F i)) :
    Jets Z 0 false F := by
  obtain ⟨R,hR⟩ := hr.profile ((cₚ).map_source hq)
  have hm := local_mild (fun i ↦ hr.fixed_reg.mul (hf i)) hq W h
  apply Jets.unChart (hp:=hq)
  apply Mild.jets
  apply hm.divide ht (hR.regular hB hr Z.limit.1) (hR.reg.comp contDiff_snd)
    (local_regular_family hf hq)
  filter_upwards [continuousAt_snd.eventually hR.eq] with z hz i
  change R z.2 * _ = _
  rw [hz]; rfl

end Recovery.Compass.Plan

end RobustWave
