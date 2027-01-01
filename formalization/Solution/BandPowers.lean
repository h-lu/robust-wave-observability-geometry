module

public import Solution.BandParameter

/-! A uniform test for powers on arbitrarily high bands. Both the threshold and the exponent may be taken to be one sufficiently large integer. -/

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


theorem below_rising (h : Poly R H) (ha : Tendsto A R.l atTop) :
    ∀ᶠ i in R.l, |H i| ≤ R.ρ i ^ A i := by
  obtain ⟨j,hj⟩ := h
  filter_upwards [hj,R.one,ha.eventually (eventually_ge_atTop j.toNat)] with i hi hp he
  rw [←zpow_natCast]
  exact hi.trans (zpow_le_zpow_right₀ hp (by omega))

theorem rapid_rising (ha : Tendsto A R.l atTop)
    (he : ∀ᶠ i in R.l, |H i| ≤ (R.ρ i ^ A i)⁻¹) : Rapid R H := by
  intro j
  filter_upwards [he,R.one,ha.eventually (eventually_ge_atTop (-j).toNat)] with i hi hp ht
  rw [←zpow_natCast,←zpow_neg] at hi
  exact hi.trans (zpow_le_zpow_right₀ hp (by omega))

theorem passage_of_good (ht : Thin R) (hd : ∀ᶠ i in R.l, 1 ≤ D i)
    (he : ∀ᶠ i in R.l, R.ρ i = (P i).scale (D i))
    (hg : ∀ k, ∀ᶠ i in R.l, (P i).Good k) : Passage R P D := by
  refine ⟨ht,hd,he,?_⟩
  intro a ha k
  let n := (-k).toNat
  apply Below.relax (e:=-(n:ℤ)) _ (by unfold n; omega)
  obtain ⟨m,hm⟩ := exists_nat_ge ((n:ℝ)/a)
  have hb := (div_le_iff₀ ha).mp hm
  filter_upwards [hg m,hd,he] with i hi hh hi'
  have hj := zero_lt_one.trans_le hh
  have hp := (P i).scale_pos hh
  rw [hi',abs_of_pos (exp_pos _),←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_zpow,
    Fuel.scale,log_mul (P i).pos.ne' hj.ne',Int.cast_neg,Int.cast_natCast]
  have hm := log_nonneg (P i).one
  have h₁ := mul_le_mul_of_nonneg_left
    (show log (P i).μ + log (D i) ≤ (log (P i).μ+1)*D i by
      linarith only [le_mul_of_one_le_right hm hh,log_le_sub_one_of_pos hj]) (Nat.cast_nonneg n)
  have hi₀ : (n:ℝ)*(log (P i).μ+1) ≤ a*(P i).l := by
    linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ log (P i).μ+1),
      mul_le_mul_of_nonneg_left hi.2 ha.le]
  linarith only [h₁,mul_le_mul_of_nonneg_right hi₀ hj.le]

theorem power_test {Y : Type*} (p : Y → Fuel) (d : Y → ℝ) {ok : ℕ → Y → Prop}
    (h : ∀ (R : Scale ℕ) (y : ℕ → Y),
      Passage R (p ∘ y) (d ∘ y) → Tendsto id R.l atTop →
      (∀ i, (p (y i)).Good i) → (∀ i, 1 ≤ d (y i)) →
      (∀ i, R.ρ i = (p (y i)).scale (d (y i))) → ∀ᶠ i in R.l, ok i (y i)) :
    ∃ n, ∀ y, (p y).Good n → 1 ≤ d y → ok n y := by
  by_contra! hn
  choose y hg hd hf using hn
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ht : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hb : Tendsto (fun i ↦ (p (y i)).scale (d (y i))) (U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun i ↦ (hg i).1.trans ((p (y i)).large_mul (hd i)))
      tendsto_natCast_atTop_atTop).mono_left ht
  let S : Scale ℕ := ⟨U,_,hb⟩
  have hh : Thin S := ⟨U,rfl⟩
  have ht' : Tendsto id S.l atTop := tendsto_id.mono_left ht
  have hs : Passage S (p ∘ y) (d ∘ y) :=
    passage_of_good hh (Eventually.of_forall hd) (Eventually.of_forall fun _ ↦ rfl)
      fun k ↦ (ht'.eventually (eventually_ge_atTop k)).mono fun i hi ↦
        (p (y i)).good_down (hg i) hi
  have := hh.live
  obtain ⟨i,hi⟩ := (h S y hs ht' hg hd fun _ ↦ rfl).exists
  exact hf i hi

end Rays

end RobustWave
