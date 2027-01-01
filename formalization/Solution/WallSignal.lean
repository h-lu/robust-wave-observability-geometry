module

public import Solution.TangentialSignal

/-! The wall frame spans every spatial direction tangent to the defining level. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass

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
variable (A : Compass B r)
local notation "cₐ" => chartAt (Vec (d+1)) A.p


omit [IsManifold Iₘ ∞ X]
variable {A}
theorem Point.spans (hp : A.Point y) (hz : A.R y = 0) :
    SpansPlane (cross A.U) A.R y := by
  obtain ⟨ht,hn⟩ := hp.wall hz
  have ha (f : V → ℝ) (hf : ∀ i, (cross A.U).act i f y = 0) (v : Vec d) :
      fderiv ℝ f y (A.U.F y (A.U.axis.axes v)) = 0 := by
    rw [←sum_axis v,map_sum,map_sum,map_sum]
    have hh (i : Fin d) : fderiv ℝ f y (A.U.F y (A.U.axis.axes (RobustWave.axis i))) = 0 := hf i
    simp [hh]
  intro f hf v hv
  obtain ⟨v,rfl⟩ := hp.aligned.surj v
  rw [δ,A.U.axis.decomp v,map_add,map_smul,map_add,map_smul,
    ha A.R (ht.flat.self_of_nhds hz),add_zero,smul_eq_mul] at hv
  have he : fderiv ℝ A.R y (A.U.F y A.U.axis.normal) = -1 := hn
  rw [he,mul_neg_one,neg_eq_zero] at hv
  rw [δ,A.U.axis.decomp v,hv,zero_smul,zero_add]
  exact ha _ (fun i ↦ congrFun (congrArg Prod.snd hf) i) _

def Point.wallMeter (hp : A.Point y) (hz : A.R y = 0) : Sensor (cross A.U) y (Trace d) :=
  faceSensor (hp.wall hz).1 (hp.spans hz)

end Recovery.Compass

end RobustWave
