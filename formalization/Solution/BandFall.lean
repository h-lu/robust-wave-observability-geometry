module

public import Solution.BandDepth

/-! Quantitative exponential comparison in the inner tube and exponential gain in the annulus. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Real Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {W : Weight R} {H D L M N : ι → ℝ} {c : Bool} {e : ℤ}
  {μ a b k l x y : ℝ} {n j m : ℕ}
variable {J z t σ K ν Ψ τ A u v : ℝ}
open Coat


theorem InBand.drop (h : InBand J x) (he : J*|y-x| ≤ 1/2) (hb : x ≤ A)
    (hν : 0 < ν) (hd : ν ≤ J^2*(y-x)) :
    ν / (2*(A+1)^2) * J ≤ Coat.rank x^2 - Coat.rank y^2 := by
  have hj := h.pos
  have hx := h.1
  have ha := hx.trans_le hb
  obtain ⟨hy,hu,_⟩ := h.close he
  have hf : 0 < ν / (2*(A+1)^2) := by positivity
  have hs : ν / (2*(A+1)^2) ≤ Coat.rank x-Coat.rank y := by
    apply le_of_mul_le_mul_right _ (mul_pos hx hy)
    rw [rank_sub hx hy]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hj)
    apply le_trans _ hd
    have hg : J*x*(J*y) ≤ (A+1)*(2*(A+1)) :=
      mul_le_mul (h.high hb) (by linarith [h.high hb,mul_le_mul_of_nonneg_left hu hj.le])
        (mul_pos hj hy).le (by linarith)
    rw [show J^2 * (ν / (2*(A+1)^2)*(x*y)) = (J*x*(J*y)) * (ν / (2*(A+1)^2)) by ring]
    exact (mul_le_mul_of_nonneg_right hg hf.le).trans_eq (by field_simp)
  rw [sq_sub_sq,mul_comm (Coat.rank x+_)]
  exact mul_le_mul hs (by linarith [h.2.2.1,rank_gt hy]) hj.le (hf.le.trans hs)

theorem compare_value (hc : l*(Coat.rank x^2 - Coat.rank y^2) ≤ 1) :
    value l y ≤ exp 1 * value l x := by
  rw [value,value,←exp_add,exp_le_exp]
  linarith

theorem compare_fall (hl : 0 < l) (hc : a*J ≤ Coat.rank x^2 - Coat.rank y^2) :
    value l x ≤ exp (-a*l*J)*value l y := by
  rw [value,value,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hc hl.le]

def dropSize (ν K τ : ℝ) := ν*(τ/(4*K))^2 / 2

theorem drop_pos (hn : 0 < ν) (hk : 0 < K) (ht : 0 < τ) :
    0 < dropSize ν K τ := by unfold dropSize; positivity

theorem gain_depth (hj : 0 < J) (hn : 0 < ν) (hk : 0 < K) (ht : 0 < τ)
    (he : K*J*σ ≤ τ/4) (he' : J^2*K*σ ≤ dropSize ν K τ)
    (hd : τ/J/2 ≤ K*(|t|+σ)) (hf : ν*t^2-K*σ ≤ y-x) :
    dropSize ν K τ ≤ J^2*(y-x) := by
  have hs : τ/(4*K) ≤ J*|t| := by
    rw [div_le_iff₀ (by positivity)]
    have hw := mul_le_mul_of_nonneg_left hd hj.le
    rw [show J*(τ/J/2) = τ/2 by field_simp] at hw
    linarith
  have hg := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ τ/(4*K)) hs 2) hn.le
  rw [mul_pow,sq_abs] at hg
  unfold dropSize at *
  linarith only [hg,he',mul_le_mul_of_nonneg_left hf (sq_nonneg J)]

end Rays

end RobustWave
