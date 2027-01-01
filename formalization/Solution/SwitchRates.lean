module

public import Solution.OrdinaryLayer

/-! The two rates used at the change of sign of the angular pairing and their exact normalized values. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {U V Y Z m n t b X : ℝ}

variable {D k' K' : ℝ}

namespace Axes
variable (T : Axes s t)

def gap (s : ℝ) := 1/s^2
def low (s : ℝ) := √(1-gap s)
def high (s t : ℝ) := t/s
def nullSymbol : Symbol := ⟨0,1,Or.inr ⟨rfl,one_ne_zero⟩⟩

include T
theorem gap_pos : 0 < gap s := by unfold gap; have := T.s_pos; positivity

theorem gap_le : gap s ≤ 1 := by
  unfold gap
  have h := T.s_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith [T.side]

theorem high_sq : high s t ^ 2 = 1+gap s := by
  unfold high gap
  rw [div_pow,T.unit]
  have h := T.s_pos
  field_simp
  ring

theorem low_sq : low s ^ 2 = 1-gap s := Real.sq_sqrt (sub_nonneg.mpr T.gap_le)

theorem high_one : 1 ≤ high s t := by
  have hp : 0 < high s t := div_pos T.time T.s_pos
  nlinarith only [hp,T.high_sq,T.gap_pos]

theorem high_two : high s t ≤ 2 := by nlinarith only [T.high_sq,T.gap_le]
theorem low_one : low s ≤ 1 := by nlinarith only [T.low_sq,T.gap_pos]

theorem short_inc : high s t - low s ≤ 2*gap s := by
  have h := T.high_one
  have hl : 0 ≤ low s := Real.sqrt_nonneg _
  have h1 : high s t-1 ≤ gap s := by nlinarith only [T.high_sq,h]
  have h2 : 1-low s ≤ gap s := by nlinarith only [T.low_sq,T.low_one,hl]
  linarith

theorem gap_choice {Q : ℝ} (hQ : 0 < Q) :
    0 < Q/s ∧ (Q/s)^2 = Q^2-(low s*Q)^2 ∧
      (Q/s)^2 = (high s t*Q)^2-Q^2 := by
  refine ⟨div_pos hQ T.s_pos,?_,?_⟩
  · rw [mul_pow,T.low_sq,gap,div_pow]
    ring
  · rw [mul_pow,T.high_sq,gap,div_pow]
    ring

theorem jump_pair {Q : ℝ} (hQ : 0 < Q) :
    low s*Q ≤ high s t*Q ∧ |high s t*Q-low s*Q| ≤ 2*(Q*gap s) := by
  have h := mul_le_mul_of_nonneg_right (T.low_one.trans T.high_one) hQ.le
  refine ⟨h,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h),← sub_mul]
  exact (mul_le_mul_of_nonneg_right T.short_inc hQ.le).trans_eq (by ring)


end Axes

end Layers

end RobustWave
