module

public import Solution.FacePool

/-! Parameters for side and interior waves. A single order of estimates will apply to growing mass and to the side at fixed mass. -/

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


structure Fuel where
  μ : ℝ
  l : ℝ
  N : ℝ
  large : 4 ≤ μ
  cost : 1 ≤ l
  budget : l ≤ μ
  carrier : |N| ≤ μ
  amplifies : l ≤ N

namespace Fuel
variable (p : Fuel)

def scale (x : ℝ) := p.μ * x
def Good (n : ℕ) := (n : ℝ) ≤ p.μ ∧ n*(log p.μ + 1) ≤ p.l
def width (n : ℕ) (x : ℝ) := p.scale x ^ n

theorem one : 1 ≤ p.μ := by linarith [p.large]
theorem pos : 0 < p.μ := zero_lt_one.trans_le p.one
theorem lpos : 0 < p.l := zero_lt_one.trans_le p.cost
theorem good_down (hg : p.Good n) (hm : m ≤ n) : p.Good m :=
  ⟨(Nat.cast_le.mpr hm).trans hg.1,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm)
    (add_nonneg (log_nonneg p.one) zero_le_one)).trans hg.2⟩

variable (hx : 1 ≤ x)
include hx
theorem large_mul : p.μ ≤ p.scale x := le_mul_of_one_le_right p.pos.le hx
theorem scale_ge : 4 ≤ p.scale x := p.large.trans (p.large_mul hx)
theorem scale_one : 1 ≤ p.scale x := p.one.trans (p.large_mul hx)
theorem scale_pos : 0 < p.scale x := p.pos.trans_le (p.large_mul hx)
theorem rank_le : x ≤ p.scale x := le_mul_of_one_le_left (zero_le_one.trans hx) p.one
theorem width_pos (n : ℕ) : 0 < p.width n x := pow_pos (p.scale_pos hx) _
theorem width_mono (hm : m ≤ n) : p.width m x ≤ p.width n x :=
  pow_le_pow_right₀ (p.scale_one hx) hm
theorem scale_le_width (hn : 1 ≤ n) : p.scale x ≤ p.width n x :=
  le_self_pow₀ (p.scale_one hx) (by omega)
theorem width_lower (hn : 1 ≤ n) (hj : j ≤ n) : p.μ * x^j ≤ p.width n x := by
  rw [width,scale,mul_pow]
  exact mul_le_mul (le_self_pow₀ p.one (by omega)) (pow_le_pow_right₀ hx hj)
    (pow_nonneg (zero_le_one.trans hx) _) (pow_nonneg p.pos.le _)

end Fuel

structure Passage (R : Scale ι) (P : ι → Fuel) (D : ι → ℝ) : Prop where
  thin : Thin R
  one : ∀ᶠ i in R.l, 1 ≤ D i
  scale : ∀ᶠ i in R.l, R.ρ i = (P i).scale (D i)
  decay : ∀ a : ℝ, 0 < a → Rapid R (fun i ↦ exp (-a*(P i).l*D i))

variable {P : ι → Fuel}

structure Journey (R : Scale ι) (P : ι → Fuel) (D : ι → ℝ) : Prop where
  thin : Thin R
  one : ∀ᶠ i in R.l, 1 ≤ D i
  large : ∀ᶠ i in R.l, R.ρ i ≤ (P i).scale (D i) ^ 2
  poly : Poly R (fun i ↦ (P i).scale (D i))
  decay : ∀ a : ℝ, 0 < a → Rapid R (fun i ↦ exp (-a*(P i).l*D i))

theorem Passage.nearby (h : Passage R P D)
    (hc : ∀ᶠ i in R.l, 1 ≤ H i ∧ D i ≤ 4*H i ∧ H i ≤ 4*D i) : Journey R P H := by
  refine ⟨h.thin,hc.mono fun _ hi ↦ hi.1,?_,?_,?_⟩
  · filter_upwards [hc,h.scale] with i hi he
    rw [he]
    have ht := (P i).scale_ge hi.1
    have hh : (P i).scale (D i) ≤ 4*(P i).scale (H i) := by
      unfold Fuel.scale
      linarith only [mul_le_mul_of_nonneg_left hi.2.1 (P i).pos.le]
    exact hh.trans (by nlinarith)
  · apply ((Poly.const R 4).mul (Poly.scale R)).mono
    filter_upwards [hc,h.scale] with i hi he
    rw [Pi.mul_apply,he,abs_of_pos ((P i).scale_pos hi.1)]
    apply le_trans _ (le_abs_self _)
    unfold Fuel.scale
    linarith only [mul_le_mul_of_nonneg_left hi.2.2 (P i).pos.le]
  · intro a ha
    apply (h.decay (a/4) (by positivity)).mono
    filter_upwards [hc] with i hi
    rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hi.2.1 (mul_pos ha (P i).lpos).le]

theorem Passage.journey (h : Passage R P D) : Journey R P D :=
  h.nearby (h.one.mono fun _ hi ↦ ⟨hi,by linarith,by linarith⟩)

end Rays

end RobustWave
