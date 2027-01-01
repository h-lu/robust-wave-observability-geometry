module

public import Solution.DisplacementSum
public import Solution.SlabAverage

/-! Combination of the two-sided growth of the prescribed norm with a time average, using one constant for both observations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {s t a y μ b M : ℝ}

def growthFactor (b μ : ℝ) : ℝ := μ * Real.exp (10 * μ * b)

theorem le_growthFactor (hp : 0 < μ) (hs : s ∈ J b) (ht : t ∈ J b) :
    μ * Real.exp (5*μ*|t-s|) ≤ growthFactor b μ := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp.le
  have h : |t-s| ≤ 2*b := abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 5*μ by positivity)]

namespace TimeWeight

def constant (W : TimeWeight s t) : ℝ := Real.sqrt (7 * W.K / (∫ r in Icc s t, W.η r^2))

def cost (W : TimeWeight s t) (b μ M : ℝ) :=
  W.constant * growthFactor b μ * (1+M)

theorem constant_pos (W : TimeWeight s t) : 0 < W.constant := by
  have := W.mass
  have := W.pos
  unfold constant
  positivity

theorem cost_pos (W : TimeWeight s t) (b : ℝ) (hM : 0 ≤ M) (hp : 0 < μ) :
    0 < W.cost b μ M := by
  have := W.constant_pos
  unfold cost growthFactor
  positivity

theorem estimate (W : TimeWeight s t) {E : ℝ → ℝ} (hM : 0 ≤ M) (hp : 0 < μ)
    (hE : IntegrableOn (fun r ↦ W.η r^2 * E r) (Icc s t))
    (hy : 0 ≤ y)
    (hg : ∀ r ∈ Icc s t, a^2 ≤ growthFactor b μ ^ 2 * E r)
    (hi : (∫ r in Icc s t, W.η r^2 * E r) ≤ 7*W.K * ((1+M^2)*y^2)) :
    a ≤ W.cost b μ M * y := by
  let G := growthFactor b μ
  let A := ∫ r in Icc s t, W.η r^2
  have hA : 0 < A := W.mass
  have hK := W.pos
  have h₁ : A * a^2 ≤ G^2 * ∫ r in Icc s t, W.η r^2 * E r := by
    unfold A
    rw [← integral_mul_const,← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun r ↦ by positivity)
      (Integrable.const_mul hE _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [mul_left_comm (G^2)]
    exact mul_le_mul_of_nonneg_left (hg _ hr) (sq_nonneg _)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hi (sq_nonneg G))
  apply le_of_sq_le_sq _ (mul_nonneg (W.cost_pos b hM hp).le hy)
  have hc : W.constant^2 = 7*W.K/A := Real.sq_sqrt (by positivity)
  rw [cost,mul_pow,mul_pow,mul_pow,hc]
  refine le_trans (b := (G^2 * (7*W.K * ((1+M^2)*y^2))) / A)
    ((le_div_iff₀ hA).mpr ((mul_comm _ _).le.trans h₂)) ?_
  calc
    _ = (7*W.K/A)*G^2*(1+M^2)*y^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1+M^2 ≤ (1+M)^2 by linarith) (by positivity)) (sq_nonneg _)

end TimeWeight

end RobustWave
