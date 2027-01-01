module

public import Solution.SwitchRates

/-! The change from the negative to the positive angular pairing. The symbol has only a mixed derivative and its scaling factor is twice the normalized outgoing rate. -/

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

def incoming (s t P R K : ℝ) := rounded P R (low s * K) (K*1) (K*high s t)
def outgoing (s t P R K : ℝ) := rounded P R (high s t * K) (K*high s t) (K*(-1))

include T

theorem switch_row (F : Size R w K (gap s)) (Q : Quality R K P c (gap s^2))
    (hc : 4 ≤ c) (hd : |d| = 1) (hw : w ≤ c*gap s^2) :
    row nullSymbol R d w K (gap s) (2*high s t)
      (incoming s t P R K) (outgoing s t P (R+d*w) K) ∈ Rows nullSymbol (capacity c) := by
  have h1 := T.high_one
  have h2 := T.high_two
  have h3 : |high s t| ≤ c := by rw [abs_of_nonneg (by linarith)]; linarith
  have h4 : |(1:ℝ)| ≤ c := by rw [abs_one]; linarith
  have ha := Q.initial h4 h3 (low s*K)
  have hz : |d*w| ≤ c*gap s^2 := by rwa [abs_mul,hd,one_mul,abs_of_pos F.width]
  have hC : 0 ≤ c := by linarith
  have hK := F.freq
  have hg := T.gap_pos
  have hb : Nearby R K (budget c) (gap s^2) (high s t) (-1) (outgoing s t P (R+d*w) K) :=
    Q.both ⟨h3,by rw [mul_div_cancel_left₀ _ hK.ne',sub_self,abs_zero]; positivity⟩
      ⟨by rw [abs_neg]; exact h4,by rw [mul_div_cancel_left₀ _ hK.ne',sub_self,abs_zero]; positivity⟩
      (by rwa [add_sub_cancel_left]) _
  have hpos : 0 < 2 * high s t := by linarith
  refine Q.mem_row F.eps T.gap_le (by rw [sq]; exact mul_le_of_le_one_right hg.le T.gap_le) hz ?_ ?_
    hpos.ne' ?_ ?_ ha hb (i := -1) (j := 1) ?_ ?_ ?_ (by norm_num) (by norm_num)
      (fun _ ↦ ⟨rfl,rfl,rfl⟩)
  · change |low s*K| ≤ _
    have h0 : 0 ≤ low s := Real.sqrt_nonneg _
    rw [abs_of_nonneg (mul_nonneg h0 hK.le)]
    exact mul_le_mul_of_nonneg_right (by linarith [T.low_one]) hK.le
  · exact (T.jump_pair F.freq).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [abs_of_pos hpos]
    linarith
  · rw [abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * high s t)).trans Q.cap
  · change _ = 2 * high s t * 0 + -1*gap s
    linear_combination -T.high_sq
  · change _ = 2 * high s t * 0 + 1*gap s
    linear_combination T.high_sq
  · change _ = 2 * high s t * 1
    ring

theorem switch (F : Size R w K (gap s)) (Q : Quality R K P c (gap s^2))
    (hc : 4 ≤ c) (hd : |d| = 1) (hw : w ≤ c*gap s^2) (hr : w ≤ R/2)
    (hs : Supplied nullSymbol (capacity c) ρ M) (he : gap s ≤ ρ)
    (hb : (1+M)*gap s ≤ η) :
    Run R d P (K^2) (η*K^2) w 0
      (incoming s t P R K) (outgoing s t P (R+d*w) K) := by
  have hK := F.freq
  have h0 : 0 ≤ low s := Real.sqrt_nonneg _
  refine ⟨decrease w (low s*K) (high s t*K),
    (mul_nonneg F.width.le (mul_nonneg h0 hK.le)).trans
      (decrease_ge F.width (T.jump_pair hK).1),_,
    F.transition (rounded_integral Q.period _ _ _ _) (rounded_integral Q.period _ _ _ _)
      hs (T.switch_row F Q hc hd hw) he (radius_half hd hr) ?_,le_rfl,fun _ ↦ shell_start _ _ _ _ F.width⟩
  change |(low s*K)^2-K^2*(2*high s t)*0-K^2| + _ ≤ _
  rw [mul_pow,T.low_sq,show (1-gap s)*K^2-K^2*(2*high s t)*0-K^2 = -(gap s*K^2) by ring,
    abs_neg,abs_of_nonneg (mul_nonneg T.gap_pos.le (sq_nonneg _))]
  exact (show gap s * K^2 + K^2 * (M * gap s) = (1+M)*gap s*K^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end Axes

end Layers

end RobustWave
