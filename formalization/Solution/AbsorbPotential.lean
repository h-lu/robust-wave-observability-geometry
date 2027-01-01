module

public import Solution.ReachArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Scalar absorption at the two-thirds scale. The two weights leave a strict exponential gap after all polynomial factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Propagation
open Real

variable {s k H l M E F A D R W O X Y Z B : ℝ}

theorem source_absorb (hk : 0 < k) (hs : 1 ≤ s)
    (hm : M^2 ≤ min 1 (k/192) * s^3)
    (hx : 0 ≤ X) (hxy : s^3*X ≤ Y)
    (hz : Z ≤ 2*M^2*X + 2*E*D) :
    48*Z ≤ k/2*Y + 96*(E*D) := by
  have hh := hm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  linarith only [hz,mul_le_mul_of_nonneg_right hh hx,mul_le_mul_of_nonneg_left hxy hk.le]

theorem away_absorb (hs : 1 ≤ s)
    (hm : M^2 ≤ min 1 (k/192) * s^3)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hf : 0 ≤ F)
    (ho : 0 ≤ O) (hw : 2*D + W ≤ 3*O)
    (hr : R ≤ (1+2*M^2)*(E*A+F*B) + 2*E*D) :
    R + E*W ≤ 3*s^3*(E*(A+O) + F*B) := by
  have hh := hm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have h1 : 1+2*M^2 ≤ 3*s^3 := by linarith only [hh,one_le_pow₀ (n := 3) hs]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ E*A+F*B by positivity)
  have h3 := mul_le_mul_of_nonneg_left hw he
  have h4 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hs) (mul_nonneg he ho)
  linarith only [hr,h2,h3,h4]

theorem collect (hH : 0 ≤ H) (hs : 1 ≤ s) (hA : 0 ≤ A)
    (hd : D ≤ A) (hy : k*Y ≤ 48*Z + H*s^8*R)
    (hz : 48*Z ≤ k/2*Y + 96*D) (hr : R ≤ 3*s^3*A) :
    k/2*Y ≤ (96+3*H)*s^11*A := by
  linarith only [hd,hy,hz,mul_le_mul_of_nonneg_left hr (show 0 ≤ H*s^8 by positivity),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 11) hs) hA]

theorem poly_exp (H : ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ᶠ s in atTop, H*s^n ≤ exp (r*s) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) r hr).const_mul H
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with s hs
  simp only [Real.rpow_natCast,neg_mul,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc] at hs
  exact ((div_lt_iff₀ (exp_pos _)).mp hs).le.trans_eq (one_mul _)

theorem remove_weights {δ L : ℝ} (hk : 0 < k) (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ s in atTop, ∀ A B U Y : ℝ, 0 ≤ A → 0 ≤ B → exp (-(δ*s))*U ≤ Y →
    k/2*Y ≤ (96+3*H)*s^11*(exp (2*L*s)*A + exp (-(2*δ*s))*B) →
      U ≤ exp ((2*L+2*δ)*s)*A + exp (-(δ/2*s))*B := by
  filter_upwards [poly_exp ((96+3*H)/(k/2)) (half_pos hδ) 11,eventually_ge_atTop (0:ℝ)]
    with s hs hs'
  intro A B U Y ha hb hy h
  have hh : (96+3*H)*s^11 ≤ k/2*exp (δ/2*s) := by
    rw [div_mul_eq_mul_div] at hs
    rw [mul_comm (k/2)]
    exact (div_le_iff₀ (half_pos hk)).mp hs
  have h1 := (mul_le_mul_of_nonneg_left hy (half_pos hk).le).trans
    (h.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
  rw [mul_assoc (k/2)] at h1
  have h2 := le_of_mul_le_mul_left h1 (half_pos hk)
  apply le_of_mul_le_mul_left _ (exp_pos (-(δ*s)))
  refine h2.trans ?_
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc _ _ B,← mul_assoc _ _ A,← mul_assoc _ _ B,
    ← exp_add,← exp_add,← exp_add,← exp_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith)) ha)
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hb)

end Propagation

end RobustWave
