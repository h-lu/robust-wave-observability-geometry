module

public import Solution.Widths

/-! The preliminary rates increase from zero to the specified incoming crossing rate. Their common angular amplitude is the positive square root of the remaining part of the prescribed band center. -/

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

namespace Settings
open Axes
variable (S : Settings P r η) {Q L₀ : ℝ}

def preRate (Q : ℝ) (i : ℕ) := low S.s * Q * (i/S.N)
def preK (Q : ℝ) (i : ℕ) := √(Q^2 - (S.preRate Q i)^2)
def preE (Q : ℝ) (i : ℕ) := (S.preWidth Q)⁻¹ / S.preK Q i

def phaseSign (i : ℕ) := (-1:ℝ)^i

theorem phase_square (i : ℕ) : (phaseSign i)^2 = 1 := by
  unfold phaseSign
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

theorem phase_abs (i : ℕ) : |phaseSign i| = 1 := by simp [phaseSign,abs_pow]

def preTone (R Q : ℝ) (i : ℕ) : Tone :=
  rounded P R (S.preRate Q i) (S.preK Q i * (phaseSign (S.N-i)*S.s)) (S.preK Q i * S.t)

theorem start_rate (Q : ℝ) : S.preRate Q 0 = 0 := by simp [preRate]

theorem end_rate (Q : ℝ) : S.preRate Q S.N = low S.s * Q := by
  rw [preRate,div_self S.n_pos.ne',mul_one]

theorem end_K (hQ : 0 < Q) : S.preK Q S.N = Q/S.s := by
  rw [preK,S.end_rate,← (S.axes.gap_choice hQ).2.1,Real.sqrt_sq (S.axes.gap_choice hQ).1.le]

theorem pre_end (R : ℝ) (hQ : 0 < Q) : S.preTone R Q S.N = incoming S.s S.t P R Q := by
  unfold preTone incoming
  rw [S.end_K hQ,S.end_rate,Nat.sub_self,phaseSign,pow_zero,one_mul,
    div_mul_cancel₀ _ S.axes.s_pos.ne',mul_one,high,div_mul_eq_mul_div,mul_div_assoc]

variable {i : ℕ}

theorem range (hQ : 0 < Q) (hi : i ≤ S.N) : S.preRate Q i ∈ Icc 0 (low S.s*Q) := by
  have hl : 0 ≤ low S.s := Real.sqrt_nonneg _
  have hn := S.n_pos
  exact ⟨by unfold preRate; positivity,mul_le_of_le_one_right (by positivity)
    ((div_le_one hn).mpr (by exact_mod_cast hi))⟩

theorem amp (hQ : 0 < Q) (hi : i ≤ S.N) :
    0 < S.preK Q i ∧ Q/S.s ≤ S.preK Q i ∧ S.preK Q i ≤ Q ∧
      (S.preRate Q i)^2-(S.preK Q i)^2*(-1) = Q^2 := by
  have hl := S.range hQ hi
  have h0 : 0 ≤ Q^2 - (low S.s*Q)^2 :=
    (S.axes.gap_choice hQ).2.1 ▸ sq_nonneg _
  have h1 : Q^2-(low S.s*Q)^2 ≤ Q^2 - (S.preRate Q i)^2 := by gcongr; exact hl.1; exact hl.2
  have hz := h0.trans h1
  have h2 : Q/S.s ≤ S.preK Q i := by
    rw [← S.end_K hQ,preK,S.end_rate,preK]
    exact Real.sqrt_le_sqrt h1
  refine ⟨(S.axes.gap_choice hQ).1.trans_le h2,h2,?_,?_⟩
  · exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hQ.le)
  · rw [preK,Real.sq_sqrt hz]
    ring

theorem increment (hQ : 0 < Q) (i : ℕ) :
    S.preRate Q i ≤ S.preRate Q (i+1) ∧
      S.preRate Q (i+1) - S.preRate Q i ≤ (S.preWidth Q)⁻¹ := by
  have h : S.preRate Q (i+1) - S.preRate Q i = low S.s*(Q/S.N) := by
    unfold preRate
    rw [Nat.cast_succ]
    ring
  have hl : 0 ≤ low S.s := Real.sqrt_nonneg _
  rw [← sub_nonneg,h,preWidth,inv_div]
  exact ⟨by positivity,mul_le_of_le_one_left (by positivity) S.axes.low_one⟩

end Settings
end Layers

end RobustWave
