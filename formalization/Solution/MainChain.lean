module

public import Solution.MainBudget

/-! Concatenation of all main layers for either sign, with at least a fixed multiple of N squared in the logarithmic decrease. -/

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

include I

theorem single (hR : r ≤ R) (hd : |d| = 1) (hi : i ≤ N) :
    Run R d P A (η*Q^2) (width L₀ N) (L₀*i) (S.mainTone R A k₀ N i)
      (S.mainTone (R+d*width L₀ N) A k₀ N (i+1)) := by
  have hm (j : ℕ) : |phaseSign j*S.s| ≤ limit S.s := by
    rw [abs_mul,phase_abs,one_mul]
    exact S.axes.s_le
  have hh (j : ℕ) : S.t^2 - (phaseSign j*S.s)^2 = 1 := by
    rw [mul_pow,phase_square,S.axes.unit]
    ring
  have hx : S.t*S.t - phaseSign (i+1)*S.s*(phaseSign (i+1+1)*S.s) = 1*(S.t^2+S.s^2) := by
    rw [show phaseSign (i+1+1) = -phaseSign (i+1) by simp [phaseSign,pow_succ]]
    linear_combination S.s^2 * phase_square (i+1)
  have hN := H.n_pos
  have e : L₀*(i:ℝ) ≤ width L₀ N * rate k₀ N i := by
    have h : L₀*(i:ℝ) = width L₀ N * (i*N) := by rw [width]; field_simp
    rw [h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left I.nonneg) H.wp.le
  exact (S.from_jump (H.jump I i) hR hd H.wp
    (H.wl.trans (H.ready.short.trans (by gcongr))) (H.wl.trans H.short)
    (H.relative_width I hi) (H.es I i) ((H.upper_e I i).trans H.fine)
    ((H.upper_e I i).trans H.small) S.axes.time_le (hm _) S.axes.time_le (hm _)
    (hh _) (hh _) hx (H.cost_bound I hi)).lower e

theorem run (hR : r+L₀ ≤ R) (hd : |d| = 1) :
    Run R d P A (η*Q^2) L₀ (L₀/4*(N:ℝ)^2) (S.mainTone R A k₀ N 0)
      (S.mainTone (R+d*L₀) A k₀ N N) (width L₀ N) := by
  let f (i : ℕ) := S.mainTone (R+d*(i*width L₀ N)) A k₀ N i
  have hN := H.n_pos
  have hw : (N:ℝ)*width L₀ N = L₀ := mul_div_cancel₀ _ hN.ne'
  have hs (i : ℕ) (hi : i < N) :
      Run (R+d*(i*width L₀ N)) d P A (η*Q^2) (width L₀ N) (L₀*i) (f i) (f (i+1)) := by
    have h := H.wp
    have hi' : (i:ℝ)*width L₀ N ≤ L₀ := le_trans (by gcongr) hw.le
    have ha := H.single I (shift_lower hd hR (by positivity) hi') hd hi.le
    rw [shift_radius] at ha
    exact ha
  have h := Run.arithmetic H.positive f L₀ hs
  simp only [f,Nat.cast_zero,zero_mul,mul_zero,add_zero,hw] at h
  rw [hw] at h
  apply h.lower
  have n : (2:ℝ) ≤ N := by exact_mod_cast H.count
  have m := mul_nonneg (mul_nonneg H.pos.le hN.le) (sub_nonneg.mpr n)
  linarith

end Main
end Settings
end Layers

end RobustWave
