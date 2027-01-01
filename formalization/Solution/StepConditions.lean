module

public import Solution.PrepRates

/-! Convenient sufficient conditions on the step width and error budget of an ordinary transition. Estimates for the entire preliminary range. -/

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

theorem from_jump (J : Jump (limit S.s) μ A k k' K K' e)
    (hR : r ≤ R) (hd : |d| = 1) (hw : 0 < w) (hw' : w ≤ R/2) (hw₁ : w ≤ 1)
    (hw₂ : w ≤ 4*e) (hs : w⁻¹ = K*e) (he : e ≤ 1) (hr : e ≤ S.ρ)
    (h1 : |X| ≤ limit S.s) (h2 : |Y| ≤ limit S.s)
    (h3 : |U| ≤ limit S.s) (h4 : |V| ≤ limit S.s)
    (hx : X^2-Y^2 = μ) (hy : U^2-V^2 = μ) (hm : X*U-Y*V = μ*(S.t^2+S.s^2))
    (hb : K^2*(S.M*e) ≤ B) :
    Run R d P A B w (w*k) (rounded P R k (K*X) (K*Y))
      (rounded P (R+d*w) k' (K'*U) (K'*V)) := by
  have hz : K⁻¹ ≤ e := by
    rw [← one_div,div_le_iff₀ J.freq,mul_comm,← hs]
    exact one_le_inv₀ hw |>.mpr hw₁
  have hQ := S.quality hR J.freq hz he (le_max_left _ (2*(limit S.s)^2))
  exact J.run ⟨S.hr.trans_le hR,hw,J.freq,J.small,hs⟩ hQ (le_max_right _ _) hd
    (hw₂.trans (mul_le_mul_of_nonneg_right (large _ _ _) J.small.le)) hw' h1 h2 h3 h4 rfl hx hy hm
    S.ordinary hr hb

theorem pw_small (H : S.Ready Q L₀) : S.preWidth Q ≤ 1/S.N ∧ (1:ℝ)/S.N ≤ 1 := by
  have hQ := H.pos
  have hn := S.n_pos
  rw [preWidth,div_le_div_iff₀ hQ hn,one_mul,← sq]
  exact ⟨H.count,(div_le_one hn).mpr S.n_ge⟩

theorem pre_e (hQ : 0 < Q) {i : ℕ} (hi : i ≤ S.N) :
    1/S.N ≤ S.preE Q i ∧ S.preE Q i ≤ S.s/S.N ∧
      (S.preWidth Q)⁻¹ = S.preK Q i * S.preE Q i := by
  obtain ⟨hk,h₁,h₂,_⟩ := S.amp hQ hi
  have hn := S.n_pos
  have h3 := (div_le_iff₀ S.axes.s_pos).mp h₁
  refine ⟨?_,?_,(mul_div_cancel₀ _ hk.ne').symm⟩
  · rw [preE,preWidth,inv_div,le_div_iff₀ hk,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rwa [one_mul]) hn.le
  · rw [preE,preWidth,inv_div,div_le_iff₀ hk,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by rwa [mul_comm S.s]) hn.le

theorem pre_jump (hQ : 0 < Q) {i : ℕ} (hi : i < S.N) :
    Jump (limit S.s) (-1) (Q^2) (S.preRate Q i) (S.preRate Q (i+1))
      (S.preK Q i) (S.preK Q (i+1)) (S.preE Q i) := by
  obtain ⟨hk,h₁,_,h₂⟩ := S.amp hQ hi.le
  obtain ⟨hk',_,_,h₃⟩ := S.amp hQ hi
  obtain ⟨h₄,h₅⟩ := S.increment hQ i
  obtain ⟨h₆,_,h₇⟩ := S.pre_e hQ hi.le
  refine ⟨S.axes.d_ge,by norm_num,h₂,h₃,(S.range hQ hi.le).1,h₄,?_,by rwa [← h₇],
    hk,hk',(one_div_pos.mpr S.n_pos).trans_le h₆⟩
  calc
    _ ≤ low S.s*Q := (S.range hQ hi).2
    _ ≤ Q := mul_le_of_le_one_left hQ.le S.axes.low_one
    _ ≤ S.preK Q i * S.s := (div_le_iff₀ S.axes.s_pos).mp h₁
    _ ≤ limit S.s * S.preK Q i := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans S.axes.s_le) hk.le

end Settings
end Layers

end RobustWave
