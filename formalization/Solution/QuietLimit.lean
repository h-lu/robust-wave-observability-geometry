module

public import Solution.ResolvedOrbit

/-! Exterior observation vanishes in the limit of shrinking convolution windows. -/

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : X → E →L[ℝ] ℝ} {g : X → ℝ} {f : ℕ → E} {v : E} {x : X} {r : ℕ → ℝ}

omit [SecondCountableTopology X] in
theorem zero_exterior (hB : Admissible B) (ha : Continuous A) (hf : Tendsto f atTop (𝓝 v))
    (hg : Continuous g) (hpos : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (h : ∀ j, (∫ x, g x * (A x (f j))^2 ∂B.vol) ≤ r j)
    (hr : Tendsto r atTop (𝓝 0)) (hx : x ∈ B.D) (hh : 0 < g x) : A x v = 0 := by
  have := hB.volumeFacts.finite
  obtain ⟨C,hC⟩ := hB.2.1.exists_bound_of_continuousOn ha.continuousOn
  have ht : Tendsto (fun j ↦ ∫ x, g x * (A x (f j))^2 ∂B.vol) atTop
      (𝓝 (∫ x, g x * (A x v)^2 ∂B.vol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := fun j x ↦ g x * (A x (f j))^2)
      (fun _ ↦ (C * (‖v‖+1))^2)
      (.of_forall fun j ↦ (hg.mul ((ha.clm_apply continuous_const).pow 2)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hf.norm.eventually (gt_mem_nhds (show ‖v‖ < ‖v‖+1 by linarith))] with j hj
      filter_upwards [hB.volumeFacts.ae_mem] with y hy
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans
        (pow_le_pow_left₀ (norm_nonneg _) (((A y).le_opNorm _).trans ?_) _)
      · simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos y).1] using (hpos y).2
      exact mul_le_mul (hC y hy) (le_of_lt hj) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
    exact Eventually.of_forall fun y ↦ (((A y).continuous.tendsto v |>.comp hf).pow 2).const_mul _
  have hc : Continuous (fun y ↦ g y * (A y v)^2) :=
    hg.mul ((ha.clm_apply continuous_const).pow 2)
  have hn : 0 ≤ fun y ↦ g y * (A y v)^2 := fun y ↦ mul_nonneg (hpos y).1 (sq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg hn (hB.vol_int hc.continuousOn)).mp
    (le_antisymm (le_of_tendsto_of_tendsto' ht hr h) (integral_nonneg hn))
  have hv : g x * (A x v)^2 = 0 := hB.eqOn_of_ae hc continuous_zero he hx
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv).resolve_left hh.ne')

end Modes

end RobustWave
