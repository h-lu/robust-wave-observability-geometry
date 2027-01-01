module

public import Solution.ChoiceJets

/-! Translation estimates for a small first jet, or for a small Lorentz contraction and a prescribed ratio in the almost null region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
variable {J : Type*} {R : (J → ℝ) → Reading d} {F : (I → ℝ) → Reading d}
    {c : ℝ}

def amp (K : ℝ) : ℝ := (K^2)⁻¹

theorem amp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (h : ‖x‖ ≤ 1) : ‖amp K • x‖ ≤ amp K := by
  have ha : 0 ≤ amp K := by unfold amp; positivity
  rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_of_le_one_right ha h

theorem amp_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hK : 10 ≤ K) (h : ‖amp K • x - amp K • y‖ ≤ a) :
    dist x y ≤ K^2 * a := by
  rw [dist_eq_norm]
  have ha : 0 < K := by linarith
  rwa [← smul_sub,norm_smul,Real.norm_eq_abs,amp,abs_of_pos (by positivity : 0 < (K^2)⁻¹),
    inv_mul_le_iff₀ (by positivity)] at h

theorem Drive.scaled (D : Drive K R) (hK : 10 ≤ K)
    {x : Row d} {y : Flat d} (hx : ‖x‖ ≤ amp K) (hy : ‖y‖ ≤ amp K) (j : J) :
    |D.push x y j| ≤ 1/K := by
  have ha : 0 < K := by linarith
  apply (D.cost x y j).trans
  exact (mul_le_mul_of_nonneg_left (max_le hx hy) ha.le).trans_eq (by unfold amp; field_simp)

def Drive.ordinary (D : Drive K R) (hK : 10 ≤ K) (τ : ℝ) :
    Shifts (Row d) ({u | ‖(R u).row‖ ≤ τ} ∩ cube J) (K^2 * (2*τ)) (1/K) where
  move x := D.push (amp K • x) 0
  bound x hx j := D.scaled hK (amp_bound hx) (by rw [norm_zero]; unfold amp; positivity) j
  separate x y _ _ u hu v hv he := by
    rw [D.add] at he
    apply amp_lower hK
    rw [← D.first u hu.2 v hv.2 _ _ he]
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add hu.1 hv.1)

def raiseTime (d : ℕ) (x : ℝ × ℝ) : Row d := (x.1,x.2,0)

theorem raiseTime_norm (x : ℝ × ℝ) : ‖raiseTime d x‖ = ‖x‖ := by
  simp [raiseTime,Prod.norm_def]

theorem near (hK : 10 ≤ K) (hτ : 2*τ ≤ (1/K)^2) {w : Reading d} (hw : w.Test τ c K) :
    w.NearNull := by
  have hk : 0 < K := by linarith
  apply (mul_le_mul_of_nonneg_left hw.2.1 (by norm_num : (0:ℝ) ≤ 2)).trans
  apply hτ.trans
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hw.2.2.2 2

theorem time_diff (hK : 10 ≤ K) {u v : Reading d}
    (hu : u.Test τ c K) (hv : v.Test τ c K) (he : u.p.2 = v.p.2)
    (hd : |u.p.1 - v.p.1| ≤ 2 * amp K) : |u.p.1 - v.p.1| ≤ K * (2*τ) := by
  have hk : 0 < K := by linarith
  have hsmall : 2 * amp K ≤ 1/K := by unfold amp; field_simp; linarith
  have hlo : 1/K ≤ |u.p.1 + v.p.1| := by
    have hl := abs_add_le (u.p.1 - v.p.1) (u.p.1 + v.p.1)
    rw [show u.p.1 - v.p.1 + (u.p.1 + v.p.1) = 2 * u.p.1 by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at hl
    linarith [hu.2.2.2]
  have hhi : |(u.p.1-v.p.1)*(u.p.1+v.p.1)| ≤ 2*τ := by
    rw [show (u.p.1-v.p.1)*(u.p.1+v.p.1) = v.Q-u.Q by
      unfold Reading.Q; rw [form_self,form_self,he]; ring]
    exact (abs_sub _ _).trans (by rw [two_mul]; exact add_le_add hv.2.1 hu.2.1)
  rw [abs_mul] at hhi
  have hh := (mul_le_mul_of_nonneg_left hlo (abs_nonneg (u.p.1-v.p.1))).trans hhi
  rwa [one_div, mul_inv_le_iff₀ hk,mul_comm (2*τ)] at hh

def price (K : ℝ) : ℝ := K^2 * (2*K + K^2 * (2 + K*(2*K) + 2*K))

theorem price_pos (hK : 10 ≤ K) : 0 < price K := by
  have hk : 0 < K := by linarith
  unfold price; positivity

theorem q_diff (hK : 10 ≤ K) (hc : |c| ≤ K) {u v : Reading d}
    (hu : u.Test τ c K) (hv : v.Test τ c K) (he : u.p.2 = v.p.2)
    (hd : |u.p.1 - v.p.1| ≤ 2 * amp K) :
    ‖u.q - v.q‖ ≤ 2*τ + K * (K * (2*τ)) := by
  have ht := time_diff hK hu hv he hd
  have hp : ‖u.p - v.p‖ ≤ K * (2*τ) := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,he,sub_self,norm_zero,
      max_eq_left (norm_nonneg _),Real.norm_eq_abs]
    exact ht
  rw [show u.q - v.q = (u.residual c - v.residual c) + c • (u.p-v.p)
      by unfold Reading.residual; rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · exact (add_le_add hu.2.2.1 hv.2.2.1).trans_eq (two_mul τ).symm
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hc hp (norm_nonneg _) ((abs_nonneg _).trans hc)

theorem Drive.detect (D : Drive K R) (hK : 10 ≤ K) (hc : |c| ≤ K)
    (hτ : 0 < τ) (hsmall : 2*τ ≤ (1/K)^2)
    {u v : J → ℝ} (hu : (R u).Test τ c K) (hv : (R v).Test τ c K)
    (hu' : u ∈ cube J) (hv' : v ∈ cube J)
    {x : ℝ × ℝ} {y : Flat d} (hx : ‖x‖ ≤ 2 * amp K)
    (he : u - v = D.push (raiseTime d x) y) :
    K^2 * ‖(x,y)‖ ≤ price K * τ := by
  have hk : 0 < K := by linarith
  have hh := D.first u hu' v hv' _ _ he
  have he₁ : (R u).v - (R v).v = x.1 := congrArg Prod.fst hh
  have he₂ : (R u).p.1 - (R v).p.1 = x.2 := congrArg (fun z ↦ z.2.1) hh
  have he₃ : (R u).p.2 = (R v).p.2 := sub_eq_zero.mp
    (show (R u).p.2 - (R v).p.2 = 0 from congrArg (fun z ↦ z.2.2) hh)
  have hd : |(R u).p.1 - (R v).p.1| ≤ 2 * amp K := by
    rw [he₂,← Real.norm_eq_abs]
    exact (norm_snd_le x).trans hx
  have hr : ‖x‖ ≤ K * (2*τ) := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,← he₁,← he₂]
    refine max_le ((abs_sub _ _).trans ?_) (time_diff hK hu hv he₃ hd)
    exact (add_le_add hu.1 hv.1).trans (by nlinarith)
  have hl := D.expand u hu' v hv' _ _ he (near hK hsmall hu)
  rw [raiseTime_norm] at hl
  have hj := (mul_le_mul_of_nonneg_left hu.2.2.2 (norm_nonneg y)).trans
    (hl.trans (mul_le_mul_of_nonneg_left (add_le_add (q_diff hK hc hu hv he₃ hd) hr) hk.le))
  rw [one_div,mul_inv_le_iff₀ hk] at hj
  rw [Prod.norm_def]
  apply (mul_le_mul_of_nonneg_left
    ((max_le_add_of_nonneg (norm_nonneg x) (norm_nonneg y)).trans (add_le_add hr hj))
    (sq_nonneg K)).trans_eq
  unfold price; ring

def Drive.lorentz (D : Drive K R) (hK : 10 ≤ K) (hc : |c| ≤ K)
    (hτ : 0 < τ) (hsmall : 2*τ ≤ (1/K)^2) :
    Shifts (Extra d) ({u | (R u).Test τ c K} ∩ cube J) (price K * τ) (1/K) where
  move z := D.push (raiseTime d (amp K • z.1)) (amp K • z.2)
  bound z hz j := D.scaled hK (by rw [raiseTime_norm]; exact amp_bound ((norm_fst_le z).trans hz))
    (amp_bound ((norm_snd_le z).trans hz)) j
  separate x y hx hy u hu v hv he := by
    rw [D.add,show raiseTime d (amp K • x.1) - raiseTime d (amp K • y.1) =
        raiseTime d (amp K • x.1 - amp K • y.1) by ext <;> simp [raiseTime]] at he
    have ha := D.detect hK hc hτ hsmall hu.1 hv.1 hu.2 hv.2
      ((norm_sub_le _ _).trans ((add_le_add (amp_bound ((norm_fst_le x).trans hx))
        (amp_bound ((norm_fst_le y).trans hy))).trans_eq (two_mul _).symm)) he
    exact (amp_lower (x := x) (y := y) hK le_rfl).trans ha

end Select

end RobustWave
