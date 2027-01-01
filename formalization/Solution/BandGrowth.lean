module

public import Solution.BandPowers

/-! Growth and decay rules on a moving band, including the fixed-parameter limit at the support edge. -/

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
variable {P : ι → Fuel} {A : ι → ℕ}


theorem fixed_passage (ht : Thin R) (p : Fuel) (hd : ∀ᶠ i in R.l, 1 ≤ D i)
    (he : ∀ᶠ i in R.l, R.ρ i = p.scale (D i))
    (hh : Tendsto D R.l atTop) : Passage R (fun _ ↦ p) D := by
  refine ⟨ht,hd,he,?_⟩
  intro a ha k
  let n := (-k).toNat
  apply Below.relax (e:=-(n:ℤ)) _ (by unfold n; omega)
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (a*p.l)
    (mul_pos ha p.lpos)).comp hh
  have hg : Tendsto (fun i ↦ p.μ^n*(D i ^ n * exp (-a*p.l*D i))) R.l (𝓝 0) := by
    simpa [Function.comp_def,rpow_natCast,neg_mul] using hl.const_mul (p.μ^n)
  filter_upwards [hg.eventually_lt_const zero_lt_one,he,hd] with i hi he' hd'
  have hp := p.scale_pos hd'
  rw [he',abs_of_pos (exp_pos _),zpow_neg,zpow_natCast,←one_div,le_div_iff₀ (by positivity),
    Fuel.scale,mul_pow]
  linarith only [hi]

namespace Journey
variable (h : Journey R P D)
include h

theorem band : Poly R D := by
  apply h.poly.mono
  filter_upwards [h.one] with i hi
  rw [abs_of_pos (zero_lt_one.trans_le hi)]
  exact ((P i).rank_le hi).trans (le_abs_self _)

theorem carrier : Poly R (fun i ↦ (P i).μ) := by
  apply h.poly.mono
  filter_upwards [h.one] with i hi
  rw [abs_of_pos (P i).pos]
  exact ((P i).large_mul hi).trans (le_abs_self _)

theorem mass : Poly R (fun i ↦ (P i).N) :=
  h.carrier.mono (Eventually.of_forall fun i ↦ (P i).carrier.trans (le_abs_self _))

theorem cost : Poly R (fun i ↦ (P i).l) := by
  apply h.carrier.mono
  exact Eventually.of_forall fun i ↦ by
    rw [abs_of_pos (P i).lpos]
    exact (P i).budget.trans (le_abs_self _)

theorem grows : Tendsto (fun i ↦ (P i).scale (D i)) R.l atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h.one,h.large,R.large.eventually (eventually_ge_atTop (b^2))]
    with i hi hl hg
  have hp := (P i).scale_pos hi
  nlinarith

theorem decay_bounded (hd : ∀ᶠ i in R.l, D i ≤ b) (ha : 0 < a) :
    Rapid R (fun i ↦ exp (-a*(P i).l)) := by
  have := h.thin.live
  obtain ⟨i,hi,hi'⟩ := (h.one.and hd).exists
  have hb := zero_lt_one.trans_le (hi.trans hi')
  apply (h.decay (a/b) (by positivity)).mono
  filter_upwards [hd] with i hh
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  have hl := (P i).lpos
  field_simp
  linarith

theorem band_change (hc : ∀ᶠ i in R.l, 1 ≤ H i ∧ D i ≤ 4*H i ∧ H i ≤ 4*D i) :
    Poly R H ∧ (∀ᶠ i in R.l, R.ρ i ≤ (P i).scale (H i)^4) ∧
    ∀ a : ℝ, 0 < a → Rapid R (fun i ↦ exp (-a*(P i).l*H i)) := by
  refine ⟨?_,?_,?_⟩
  · apply ((Poly.const R 4).mul h.band).mono
    filter_upwards [hc] with i hi
    rw [abs_of_pos (zero_lt_one.trans_le hi.1)]
    exact hi.2.2.trans (le_abs_self _)
  · filter_upwards [hc,h.one,h.large] with i hi hp he
    have hu := (P i).scale_ge hi.1
    have hh : (P i).scale (D i) ≤ 4*(P i).scale (H i) := by
      unfold Fuel.scale
      linarith only [mul_le_mul_of_nonneg_left hi.2.1 (P i).pos.le]
    rw [show 4 = 2*2 from rfl, pow_mul]
    exact he.trans (pow_le_pow_left₀ ((P i).scale_pos hp).le (by nlinarith) _)
  · intro a ha
    apply (h.decay (a/4) (by positivity)).mono
    filter_upwards [hc] with i hi
    rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hi.2.1 (mul_pos ha (P i).lpos).le]

end Journey

end Rays

end RobustWave
