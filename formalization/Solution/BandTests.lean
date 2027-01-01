module

public import Solution.Massive

/-! Tests on the positive-height set. A common scale permits moving bands, arbitrary choices of centers, and the fixed-parameter limit at the side. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool}

open StarFront

structure Test (T : Track d (Vec d) W) (Q : ι → Batch P) : Prop where
  thin : Thin R
  active : ∀ᶠ i in R.l, P.Active (T.atPt i)
  large : ∀ᶠ i in R.l, R.ρ i ≤ ((Q i).scale (P.m (T.atPt i)))^2
  poly : Poly R (fun i ↦ (Q i).scale (P.m (T.atPt i)))
  decay : ∀ a : ℝ, 0 < a → Rapid R
    (fun i ↦ exp (-a*(Q i).l*P.m (T.atPt i)))

namespace Test
variable (h : Test T Q)
include h

theorem μ : Poly R (fun i ↦ (Q i).μ) := by
  apply h.poly.mono
  filter_upwards [h.active] with i hi
  rw [abs_of_pos (Q i).μpos]
  exact ((Q i).μ_le (Region.m_gt hi.2).le).trans (le_abs_self _)

theorem m : Poly R (fun i ↦ P.m (T.atPt i)) := by
  apply h.poly.mono
  filter_upwards [h.active] with i hi
  have hh := zero_lt_one.trans (Region.m_gt hi.2)
  rw [abs_of_pos hh]
  apply le_trans _ (le_abs_self _)
  exact le_mul_of_one_le_left hh.le (by linarith [(Q i).large])

theorem mass : Poly R (fun i ↦ (Q i).N) := by
  apply h.μ.mono
  exact Eventually.of_forall fun i ↦ by
    rw [abs_of_pos (Q i).Npos,abs_of_pos (Q i).μpos]
    exact (Q i).carrier

theorem shift : Poly R (fun i ↦ (Q i).T) := by
  apply h.μ.mono
  exact Eventually.of_forall fun i ↦ by
    rw [abs_of_pos (Q i).Tpos,abs_of_pos (Q i).μpos]
    exact (Q i).shift

theorem setup : Kernel.Setup P.p T P.M (fun i ↦ (Q i).T) (fun i ↦ (Q i).N) :=
  ⟨h.shift,h.mass,h.active.mono fun i hi ↦ (Q i).patch hi⟩

theorem cost_decay (hb : ∀ᶠ i in R.l, P.m (T.atPt i) ≤ 2) (a : ℝ) (ha : 0 < a) :
    Rapid R (fun i ↦ exp (-a*(Q i).l)) := by
  apply (h.decay (a/2) (half_pos ha)).mono
  filter_upwards [hb] with i hi
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi (mul_pos ha (Q i).lpos).le]

variable (ht : ∀ᶠ i in R.l, (S i).tube (Q i) (T.atPt i))
include ht

theorem band_poly : Poly R (fun i ↦ (S i).J) := by
  apply ((Poly.const R 2).mul h.m).mono
  filter_upwards [ht] with i hi
  rw [abs_of_pos (S i).pos]
  exact hi.bounds.2.1.trans (le_abs_self _)

theorem width_poly : Poly R (fun i ↦ (S i).K (Q i)) :=
  (h.μ.mul (h.band_poly ht)).pow 4

theorem width_high : ∀ᶠ i in R.l, R.ρ i ≤ (S i).K (Q i) := by
  filter_upwards [h.large,ht] with i hi ha
  have hl := (Q i).scale_high (S i).one
  have hx := zero_lt_one.trans (Region.m_gt ha.bounds.1)
  have hu : (Q i).scale (P.m (T.atPt i)) ≤ 4*(Q i).scale (S i).J := by
    unfold Batch.scale
    linarith only [mul_le_mul_of_nonneg_left ha.bounds.2.2 (Q i).μpos.le]
  apply hi.trans
  apply (pow_le_pow_left₀ (mul_pos (Q i).μpos hx).le hu 2).trans
  change _ ≤ (Q i).scale (S i).J ^ 4
  rw [mul_pow,pow_succ _ 3]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hl 2)
    (sq_nonneg ((Q i).scale (S i).J))]

theorem fringe : Rapid R (fun i ↦ exp (-P.slope*(Q i).l*(S i).J)) := by
  apply (h.decay (P.slope/4) (by have := P.slope_pos; positivity)).mono
  filter_upwards [ht] with i hi
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hi.bounds.2.2 (mul_pos P.slope_pos (Q i).lpos).le]

end Test

end Packet

end RobustWave
