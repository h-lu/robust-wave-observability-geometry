module

public import Solution.FullCost
public import Solution.Observations

/-! Uniform absorption of the propagation and growth factors, including zero potential bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {s t b μ M K D : ℝ}

theorem massScale_le (hM : 0 ≤ M) (hμ : μ^2 = 1 + M) :
    μ ≤ 2 + M ^ (2/3:ℝ) := by
  rcases le_total M 1 with h|h
  · have hh : μ ≤ 2 := le_of_sq_le_sq (by linarith) (by norm_num)
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have hh : μ ≤ 1 + Real.sqrt M := le_of_sq_le_sq
    (by nlinarith [Real.sq_sqrt hM,Real.sqrt_nonneg M]) (by positivity)
  rw [Real.sqrt_eq_rpow] at hh
  exact hh.trans (add_le_add one_le_two (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))

theorem growth_absorb {K D : ℝ} (hK : 0 < K) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ M μ : ℝ, 0 ≤ M → μ^2 = 1+M →
      K*Real.exp (D*μ) ≤ upperCost C M := by
  let C := K*Real.exp (D*2) + D
  have hc : K*Real.exp (D*2) ≤ C := le_add_of_nonneg_right hD
  have hd : D ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,lt_of_lt_of_le (by positivity) hc,fun M μ hM hμ ↦ ?_⟩
  rw [upperCost]
  refine le_trans (b := K*Real.exp (D*(2+M^(2/3:ℝ))))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (massScale_le hM hμ) hD)) hK.le) ?_
  rw [mul_add,Real.exp_add,← mul_assoc]
  exact mul_le_mul hc (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity)))
    (by positivity) ((by positivity : 0 ≤ K*Real.exp (D*2)).trans hc)

theorem TimeWeight.exponential (W : TimeWeight s t) (hμ : μ^2 = 1 + M) (hp : 0 ≤ μ) :
    W.cost b μ M ≤ W.constant * Real.exp ((3 + 10*b)*μ) := by
  have h := W.constant_pos
  have hx : μ ≤ Real.exp μ := by linarith [Real.add_one_le_exp μ]
  have he := Real.exp_nat_mul μ 3
  norm_num at he
  rw [TimeWeight.cost,growthFactor,← hμ,show (3+10*b)*μ = 3*μ+10*μ*b by ring,Real.exp_add,he]
  convert! mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hx 3)
    (Real.exp_pos (10*μ*b)).le) h.le using 1
  ring

theorem TimeWeight.absorb (W : TimeWeight s t) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ M μ : ℝ, 0 ≤ M → μ^2 = 1+M → 0 < μ →
      W.cost b μ M ≤ upperCost C M := by
  obtain ⟨C,hC,h⟩ := growth_absorb W.constant_pos (show 0 ≤ 3+10*b by positivity)
  exact ⟨C,hC,fun M μ hM hμ hp ↦ (W.exponential hμ hp.le).trans (h M μ hM hμ)⟩

end RobustWave
