module

public import Solution.ToneBounds

/-! Bounds for the extreme frequencies and exact equality of the incoming main mode with the outgoing mode of the crossing layer. -/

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
variable {N i : ℕ} {k₀ : ℝ}
namespace Main
variable {S : Settings P r η} (H : S.Main Q L₀ N) (I : S.Initial Q A k₀)
include H

theorem sq_one : 1 ≤ (N:ℝ)^2 := by
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast H.positive
  exact one_le_pow₀ h

theorem main_bound (I : S.Initial Q A k₀) (hR : |R| ≤ c) (hi : i ≤ N) :
    Controlled (S.mainTone R A k₀ N i) (toneBound P (limit S.s) c * (N:ℝ)^2) :=
  rounded_bound S.hp (zero_lt_one.trans_le S.axes.d_ge) hR H.sq_one (I.rate_pos S N i)
    (H.rate_le S I hi) (I.band S H.ready.pos N i).1.le (H.freq_le S I hi)
    S.axes.time_le (by rw [abs_mul,phase_abs,one_mul]; exact S.axes.s_le)

theorem pre_bound (hR : |R| ≤ c) :
    Controlled (S.preTone R Q 0) (toneBound P (limit S.s) c * (N:ℝ)^2) := by
  obtain ⟨h,_,h',_⟩ := S.amp H.ready.pos (Nat.zero_le _)
  have h₁ : S.preRate Q 0 = 0 := S.start_rate Q
  exact rounded_bound S.hp (zero_lt_one.trans_le S.axes.d_ge) hR H.sq_one h₁.ge
    (by rw [h₁]; positivity) h.le (by linarith only [h',H.upper,H.sq_one])
    (by rw [abs_mul,phase_abs,one_mul]; exact S.axes.s_le) S.axes.time_le

theorem match_cross (R : ℝ) :
    S.mainTone R (Q^2) (high S.s S.t*Q) N 0 = outgoing S.s S.t P R Q := by
  have hh : rate (high S.s S.t*Q) N 0 = high S.s S.t*Q := by simp [rate]
  have ha := S.axes.gap_choice H.ready.pos
  have hf : freq (Q^2) (high S.s S.t*Q) N 0 = Q/S.s := by
    rw [freq,hh,← ha.2.2,Real.sqrt_sq ha.1.le]
  unfold mainTone outgoing
  rw [hh,hf,show phaseSign (0+1) = -1 by simp [phaseSign]]
  congr 1
  · rw [high,div_mul_eq_mul_div,mul_div_assoc]
  · have hs := S.axes.s_pos
    field_simp

theorem core_width : L₀/(N:ℝ)^2 ≤ width L₀ N := by
  have hN := H.n_pos
  have hL := H.pos
  have h : 1 ≤ (N:ℝ) := by exact_mod_cast H.positive
  exact div_le_div_of_nonneg_left hL.le hN (by nlinarith)

theorem core_prep : L₀/(N:ℝ)^2 ≤ S.preWidth Q := by
  have hn := H.n_pos
  have hQ := H.ready.pos
  exact (div_le_div_of_nonneg_right (H.short.trans S.n_ge) (sq_nonneg (N:ℝ))).trans
    (div_le_div_of_nonneg_left S.n_pos.le hQ H.upper)

end Main
end Settings
end Layers

end RobustWave
