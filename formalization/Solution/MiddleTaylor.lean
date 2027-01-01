module

public import Solution.MiddleVariation

/-! A first-order expansion of displacement against each smooth core test, uniform along the normalized sequence and inherited by the strong limit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

namespace Run
variable (R : Run hB b M n) (g : Core hB n)

theorem initial_increment (ht : t ∈ J b) :
    ⟪R.U t,valL hB n g⟫ - ⟪R.U (-b),valL hB n g⟫ =
      past b (fun s ↦ ⟪R.Z s,embed hB n g⟫) t := by
  rw [past,past_inner ht R.wave.vel,← R.wave.first t ht,
    ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,inner_sub_left]

theorem taylor (hr : R.size (-b) = 1) (ht : 0 ≤ t) (hb : t ≤ b) :
    |⟪R.U t,valL hB n g⟫ - ⟪R.U 0,valL hB n g⟫ - t * ⟪R.Z 0,embed hB n g⟫| ≤
      t^2 * speedCost b M g := by
  let d (r : ℝ) := ⟪R.Z r,embed hB n g⟫
  have hi : Integrable d 𝕞 :=
    (R.wave.vel.inner (𝕜 := ℝ) continuousOn_const).integrableOn_compact isCompact_Icc
  have h₀ : 0 ∈ J b := ⟨neg_nonpos.mpr R.hb.le,R.hb.le⟩
  have hw : ⟪R.U t,valL hB n g⟫ - ⟪R.U 0,valL hB n g⟫ =
      ∫ s in Icc 0 t, d s := by
    rw [← past_diff ht hb hi]
    unfold d
    rw [← R.initial_increment g ⟨h₀.1.trans ht,hb⟩,← R.initial_increment g h₀]
    ring
  have he : (∫ s in Icc 0 t, d s) - t * ⟪R.Z 0,embed hB n g⟫ =
      ∫ s in Icc 0 t, d s - d 0 := by
    rw [integral_sub (IntegrableOn.mono_set hi (middle_span ht hb))
      (integrableOn_const isCompact_Icc.measure_lt_top.ne),setIntegral_const,
      Real.volume_real_Icc_of_le ht,sub_zero,smul_eq_mul]
  rw [hw,he,← Real.norm_eq_abs]
  refine le_trans (b := ∫ _s in Icc 0 t, t * speedCost b M g)
    (norm_integral_le_of_norm_le (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (R.speed_change g hr hs.1 (hs.2.trans hb)).trans
      (mul_le_mul_of_nonneg_right hs.2 (speed_pos g R.hM))
  rw [setIntegral_const,Real.volume_real_Icc_of_le ht,sub_zero,smul_eq_mul,← mul_assoc,← sq]

end Run
namespace Limit
variable (E₀ : Limit hB b M O n) (g : Core hB n)

theorem taylor (ht : 0 ≤ t) (hb : t ≤ b) :
    |⟪E₀.pos t,valL hB n g⟫ - ⟪E₀.pos 0,valL hB n g⟫ - t * ⟪E₀.vel,embed hB n g⟫| ≤
      t^2 * Run.speedCost b M g := by
  have hu := E₀.pointwise (t := t) ⟨E₀.time_zero.1.trans ht,hb⟩
  have hv := E₀.pointwise E₀.time_zero
  exact le_of_tendsto' (((hu.inner (𝕜 := ℝ) tendsto_const_nhds).sub (hv.inner (𝕜 := ℝ) tendsto_const_nhds)).sub
    ((E₀.middle.inner (𝕜 := ℝ) tendsto_const_nhds).const_mul t)).abs
    (fun j ↦ (E₀.seq j).taylor g (E₀.unit j) ht hb)

end Limit

end Endpoint

end RobustWave
