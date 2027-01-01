module

public import Solution.FinitePropagation

/-! Pointwise recovery of prescribed smooth displacement on the closed domain from any sufficiently high finite resolvent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet WaveSpeed
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
variable (Y : Atlas B) {p : ℕ} {χ : X → ℝ} {L t : ℝ} {F : Lp (Vec n) 2 B.vol}
  {u : Core hB n} {x : X}


include D in
theorem prescribed (i : Fin n) (hp : d+2 ≤ 2*p+2)
    (hf : resolve hB n p F = Core.embed hB n u) (hx : x ∈ B.D) :
    Y.paint i (resolve hB n p F) x = u.rep x i := by
  obtain ⟨A,ha,he⟩ := Y.paint_op hB i (p := p) (k := 0) hp
  let W := fun j ↦ D.softened (window j) F p
  have ht : Tendsto (fun j ↦ Core.valL hB n ((W j).slice Y 0)) atTop (𝓝 (Core.valL hB n u)) := by
    have hv := ((T).continuous.tendsto _).comp
      (((resolve hB n p).continuous.tendsto _).comp (D.soft_initial F))
    rw [hf,H₀.value_embed] at hv
    simp_rw [Swing.value]
    exact hv
  obtain ⟨s,hs,hsl⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh (j : ℕ) : Core.valL hB n ((W j).slice Y 0) =ᵐ[B.vol] ((W j).slice Y 0).rep :=
    ((W j).slice Y 0).valL_ae
  rw [← he]
  apply hB.eqOn_of_ae (u := fun y ↦ A y F) (v := compReal i u.rep)
    (ha.continuous.clm_apply continuous_const) (compReal_smooth i u.test.1).continuous _ hx
  filter_upwards [ae_all_iff.mpr hh,hsl,u.valL_ae] with y hy hlim hy'
  rw [compReal_apply,← hy']
  have hv := ((EuclideanSpace.proj i : Vec n →L[ℝ] ℝ).continuous.tendsto _).comp hlim
  apply tendsto_nhds_unique_of_eventuallyEq
    ((((A y).continuous.tendsto F).comp (D.soft_initial F)).comp hs.tendsto_atTop) hv
  filter_upwards with j
  change A y (D.average (window (s j)) F 0) =
    Core.valL hB n ((W (s j)).slice Y 0) y i
  rw [hy (s j),he]
  exact (D.soft_field Y (window (s j)) F p i (0,y)).symm

end Modes

end RobustWave
