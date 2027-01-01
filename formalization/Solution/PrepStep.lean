module

public import Solution.StepConditions

/-! Each preliminary step is timelike with alternating spatial signs. Its outgoing frequency at the common interface equals the next incoming frequency. -/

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

theorem flip_sign {i n : ℕ} (hi : i < n) :
    phaseSign (n-i) = -phaseSign (n-(i+1)) := by
  rw [show n-i = n-(i+1)+1 by omega]
  simp [phaseSign,pow_succ]

theorem pre_pair (i : ℕ) : (phaseSign i*S.s)^2-S.t^2 = -1 := by
  rw [mul_pow,phase_square,S.axes.unit]
  ring

theorem pre_cross {i : ℕ} (hi : i < S.N) :
    phaseSign (S.N-i)*S.s*(phaseSign (S.N-(i+1))*S.s)-S.t*S.t = -1*(S.t^2+S.s^2) := by
  rw [flip_sign hi]
  linear_combination -S.s^2 * phase_square (S.N-(i+1))

theorem pre_cost (hQ : 0 < Q) {i : ℕ} (hi : i ≤ S.N) :
    (S.preK Q i)^2*(S.M*S.preE Q i) ≤ η*Q^2 := by
  have e := (S.pre_e hQ hi).2.1
  obtain ⟨h,_,h',_⟩ := S.amp hQ hi
  have g := S.cost
  rw [mul_comm η]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left e g.le).trans S.allowed) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by gcongr) S.ht.le)

theorem pre_step (H : S.Ready Q L₀) (hR : r ≤ R) (hd : |d| = 1)
    {i : ℕ} (hi : i < S.N) :
    Run R d P (Q^2) (η*Q^2) (S.preWidth Q) 0 (S.preTone R Q i)
      (S.preTone (R+d*S.preWidth Q) Q (i+1)) := by
  obtain ⟨h₁,h₂⟩ := S.pw_small H
  obtain ⟨h₃,h₄,h₅⟩ := S.pre_e H.pos hi.le
  have t (j : ℕ) : |phaseSign j*S.s| ≤ limit S.s := by
    rw [abs_mul,phase_abs,one_mul]
    exact S.axes.s_le
  exact (S.from_jump (S.pre_jump H.pos hi) hR hd (S.pw_pos H.pos)
    ((H.pw S).trans (H.short.trans (by gcongr))) (h₁.trans h₂)
    (by linarith only [h₁,h₃,S.pw_pos H.pos]) h₅
    (h₄.trans S.fine) (h₄.trans S.ready) (t _) S.axes.time_le (t _) S.axes.time_le
    (S.pre_pair _) (S.pre_pair _) (S.pre_cross hi) (S.pre_cost H.pos hi.le)).lower
      (mul_nonneg (S.pw_pos H.pos).le (S.range H.pos hi.le).1)

end Settings
end Layers

end RobustWave
