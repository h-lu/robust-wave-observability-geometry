module

public import Solution.SentState
public import Solution.RepairFields

/-! The exact metric Laplacian of the regular representatives and their massive equation on the body. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes.Swing

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
variable {D} {f : ℝ → Lp (Vec n) 2 B.vol} (h : D.Swing f) (Y : Atlas B)
open Transmute
variable {S M N : ℝ} (ρ : Window) (c : Bool)


def warm_slice (ht : 0 < S) (N t : ℝ) : Core hB n :=
  Y.state (h.warm_regular ρ c ht N t)

theorem warm_rep (ht : 0 < S) (N t : ℝ) (i : Fin n) (x : X) :
    (h.warm_slice Y ρ c ht N t).rep x i = h.wave Y ρ c S N i (t,x) :=
  Y.represents _ i x

theorem warm_shift (ht : 0 < S) (N t : ℝ) :
    Core.shift hB n (h.warm_slice Y ρ c ht N t) = send ρ c S N (boost f) t := by
  apply hilbert_inner_ext D.b
  intro i
  rw [← D.val,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
    Compatible.adjoint_core,warm_slice,Y.realizes]
  rfl

theorem warm_point (ht : 0 < S) (N t : ℝ) {x : X} (hx : x ∈ B.D) :
    (h.next.warm_slice Y ρ c ht N t).rep x = (h.warm_slice Y ρ c ht N t).rep x -
      lap B (h.warm_slice Y ρ c ht N t).rep x := by
  let u := h.warm_slice Y ρ c ht N t
  let v := h.next.warm_slice Y ρ c ht N t
  apply hB.eqOn_of_ae (u := v.rep) (v := u.rep - lap B u.rep)
    v.test.1.continuous (u.test.1.continuous.sub (hB.lap_smooth u.test.1).continuous) _ hx
  have hv : Core.valL hB n v = Core.shift hB n u := by
    rw [←H₀.value_embed,show Core.embed hB n v = _ from Y.realizes _,
      h.next.warm_value ρ c ht]
    exact (h.warm_shift Y ρ c ht N t).symm
  exact v.valL_ae.symm.trans (hv ▸ u.shift_ae)

theorem wave_lap (ht : 0 < S) (N : ℝ) (i : Fin n) {z : ℝ × X} (hz : z.2 ∈ B.D) :
    spaceLap B (h.wave Y ρ c S N i) z =
      h.wave Y ρ c S N i z - h.next.wave Y ρ c S N i z := by
  let A := (EuclideanSpace.proj i : Vec n →L[ℝ] ℝ)
  let u := h.warm_slice Y ρ c ht N z.1
  have he : (fun x ↦ h.wave Y ρ c S N i (z.1,x)) = A ∘ u.rep :=
    funext fun x ↦ (h.warm_rep Y ρ c ht N z.1 i x).symm
  rw [spaceLap,he,lap_map B A (u.test.1 z.2)]
  rw [← sub_sub_cancel (u.rep z.2) (lap B u.rep z.2),← h.warm_point Y ρ c ht N z.1 hz,map_sub]
  exact congrArg₂ (· - ·) (h.warm_rep Y ρ c ht N z.1 i z.2) (h.next.warm_rep Y ρ c ht N z.1 i z.2)

end Modes.Swing

end RobustWave
