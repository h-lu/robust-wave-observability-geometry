module

public import Solution.CosineOrbit
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Smooth time averages of the Hilbert cosine family and preservation of its exact frequencies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Modes

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
  [MeasurableSpace X] {B : Body d X} [IsManifold 𝓘(ℝ,Vec d) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)


abbrev Window := ContDiffBump (0:ℝ)

def average (ρ : Window) (F : L₂) (s : ℝ) : L₂ :=
    ∫ a, ρ.normed volume a • D.orbit F (s-a)

theorem average_integrable (ρ : Window) (F : L₂) (s : ℝ) :
    Integrable (fun a ↦ ρ.normed volume a • D.orbit F (s-a)) volume :=
  ((ρ.contDiff_normed (n:=0)).continuous.smul
    ((D.orbit_continuous F).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (ρ.hasCompactSupport_normed.smul_right)

theorem average_smooth (ρ : Window) (F : L₂) :
    ContDiff ℝ ∞ (D.average ρ F) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    ρ.contDiff_normed (D.orbit_continuous F).locallyIntegrable

theorem average_limit {ι : Type*} {l : Filter ι} {ρ : ι → Window}
    (h : Tendsto (fun j ↦ (ρ j).rOut) l (𝓝 0)) (F : L₂) (s : ℝ) :
    Tendsto (fun j ↦ D.average (ρ j) F s) l (𝓝 (D.orbit F s)) :=
  ContDiffBump.convolution_tendsto_right (μ := volume) (g := fun _ ↦ D.orbit F)
    h (Eventually.of_forall fun _ ↦ (D.orbit_continuous F).aestronglyMeasurable)
    (((D.orbit_continuous F).tendsto s).comp tendsto_snd) tendsto_const_nhds

theorem average_even (ρ : Window) (F : L₂) (s : ℝ) :
    D.average ρ F (-s) = D.average ρ F s := by
  unfold average
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with a
  simp only [ContDiffBump.normed_neg, show -s - -a = -(s-a) by ring,D.orbit_even]

theorem map_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : L₂ →L[ℝ] E) (ρ : Window) (F : L₂) (s : ℝ) :
    A (D.average ρ F s) = ∫ a, ρ.normed volume a • A (D.orbit F (s-a)) := by
  rw [average, ← A.integral_comp_comm (D.average_integrable ρ F s)]
  simp_rw [map_smul]

theorem average_coeff (ρ : Window) (F : L₂) (s : ℝ) (i : D.idx) :
    ⟪D.b i, D.average ρ F s⟫ = cos (D.freq i * s) * ⟪D.b i,D.average ρ F 0⟫ := by
  let A : L₂ →L[ℝ] ℝ := innerSL ℝ (D.b i)
  suffices A (D.average ρ F s + D.average ρ F (-s)) =
      (2 * cos (D.freq i * s)) * A (D.average ρ F 0) by
    rw [map_add,average_even] at this
    change A _ = _ * A _
    linarith
  rw [average,average,← integral_add (D.average_integrable _ _ _) (D.average_integrable _ _ _),
    ← A.integral_comp_comm (show Integrable (fun a ↦ ρ.normed volume a • D.orbit F (s-a) +
      ρ.normed volume a • D.orbit F (-s-a)) volume from (D.average_integrable ρ F s).add (D.average_integrable ρ F (-s))),
    D.map_average, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  have hA (u : L₂) : A u = ⟪D.b i,u⟫ := rfl
  simp only [hA,inner_add_right,real_inner_smul_right,D.orbit_coeff,
    mul_sub,mul_neg,cos_sub,sin_neg,cos_neg, mul_zero,sin_zero,cos_zero]
  ring

end Modes

end RobustWave
