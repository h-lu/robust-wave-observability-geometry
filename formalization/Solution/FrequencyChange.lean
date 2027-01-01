module

public import Solution.RowMembership

/-! Control of the change of angular amplitude when the directed radial decay is increased. This covers both ordinary and preparatory layers. -/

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


structure Jump (D μ A k k' K K' e : ℝ) : Prop where
  bound : 1 ≤ D
  sign : |μ| = 1
  old : k^2 - K^2*μ = A
  next : k'^2 - K'^2*μ = A
  start : 0 ≤ k
  inc : k ≤ k'
  upper : k' ≤ D*K
  diff : k'-k ≤ K*e
  freq : 0 < K
  other : 0 < K'
  small : 0 < e

namespace Jump
variable (H : Jump D μ A k k' K K' e)
include H

theorem change : |K'-K| ≤ 2*D*K*e := by
  have hK := H.freq
  have hK' := H.other
  have hD := H.bound
  have hk := H.start
  have hk' := hk.trans H.inc
  have ha : (K'-K)*(K'+K)*μ = (k'-k)*(k'+k) := by
    linear_combination H.old - H.next
  have he : |K'-K| * (K'+K) = (k'-k)*(k'+k) := by
    have hb := congrArg abs ha
    rw [abs_mul,H.sign,mul_one,abs_mul,abs_of_pos (add_pos hK' hK),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr H.inc) (add_nonneg hk' hk))] at hb
    exact hb
  have hc := H.small
  apply le_of_mul_le_mul_right _ hK
  calc
    |K'-K| * K ≤ |K'-K| * (K'+K) := by gcongr; linarith
    _ = _ := he
    _ ≤ (K*e)*(2*D*K) := mul_le_mul H.diff (by linarith only [H.inc,H.upper])
      (add_nonneg hk' hk) (by positivity)
    _ = _ := by ring

theorem approx (hC : 2*D^2 ≤ c) (hX : |X| ≤ D) :
    Near c e X (K'*X/K) := by
  have hK := H.freq
  have hD := H.bound
  have he := H.small
  refine ⟨hX.trans (by nlinarith only [hD,hC]),?_⟩
  rw [div_sub' hK.ne',← sub_mul,abs_div,abs_of_pos hK,abs_mul,div_le_iff₀ hK]
  apply (mul_le_mul H.change hX (abs_nonneg _) (by positivity)).trans
  calc
    _ = 2*D^2*e*K := by ring
    _ ≤ _ := by gcongr

theorem row_bound (Q : Quality R K P c e) (hC : 2*D^2 ≤ c)
    (hw : |d*w| ≤ c*e) (h1 : |X| ≤ D) (h2 : |Y| ≤ D) (h3 : |U| ≤ D) (h4 : |V| ≤ D)
    (hd : L.diag = 1) (hx : X^2-Y^2 = μ) (hy : U^2-V^2 = μ)
    (hm : X*U-Y*V = μ*L.cross) :
    row L R d w K e μ (rounded P R k (K*X) (K*Y))
      (rounded P (R+d*w) k' (K'*U) (K'*V)) ∈ Rows L (capacity c) := by
  have hD := H.bound
  have hb : D ≤ c := by nlinarith only [hC,hD]
  have hp := Q.initial (h1.trans hb) (h2.trans hb) k
  have hq := Q.both (H.approx hC h3) (H.approx hC h4)
    (s := R+d*w) (by rwa [add_sub_cancel_left]) k'
  refine Q.mem_row H.small Q.small le_rfl hw ?_ ?_ ?_ ?_ ?_ hp hq (i := 0) (j := 0)
    ?_ ?_ hm (by norm_num) (by norm_num) ?_
  · change |k| ≤ _
    rw [abs_of_nonneg H.start]
    exact (H.inc.trans H.upper).trans (mul_le_mul_of_nonneg_right hb H.freq.le)
  · change |k'-k| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr H.inc)]
    exact H.diff.trans (le_mul_of_one_le_left (mul_pos H.freq H.small).le Q.cap)
  · exact abs_ne_zero.mp (by rw [H.sign]; norm_num)
  · rw [H.sign]
    exact Q.cap
  · rw [abs_inv,H.sign,inv_one]
    exact Q.cap
  · simpa only [hd,mul_one,zero_mul,add_zero,← sq] using hx
  · simpa only [hd,mul_one,zero_mul,add_zero,← sq] using hy
  · intro h
    exact False.elim (zero_ne_one (h.symm.trans hd))

end Jump

end Layers

end RobustWave
