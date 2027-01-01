module

public import Solution.CountableChoice

/-! The reciprocal threshold has polynomial growth, including after taking a varying index along a track. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}

open Lorentz.Repair
variable {ι : Type*} {R : Scale ι} {k m a₁ a₂ f : ι → ℝ} {W : Weight R}

theorem poly_charge (n : ℕ) (hk : Poly R k) (ha : Poly R a₁) (hb : Poly R a₂) :
    Poly R (fun i ↦ charge n (k i) (a₁ i) (a₂ i)) := by
  have h := ((((Poly.const R 3).mul hk).mul ha).pow n).mul (Poly.const R (exp 2))
  exact ((Poly.const R 1).add (h.mul (hb.pow (n+1)))).add ((Poly.const R 4).mul (hk.pow 2))

theorem poly_price (hk : Poly R k) : Poly R (fun i ↦ price (k i)) := by
  have h := (Poly.const R 2).mul hk
  exact (hk.pow 2).mul (h.add ((hk.pow 2).mul (((Poly.const R 2).add (hk.mul h)).add h)))

theorem poly_cutoff (d : ℕ) (hk : Poly R k) (hm : Poly R m⁻¹) :
    Poly R (fun i ↦ (cutoff d (k i) (m i))⁻¹) := by
  let r := fun i ↦ m i / firstCharge d (k i)
  let L := fun i ↦ 4*k i / r i
  let t := fun i ↦ m i / nextCharge d (L i)
  have hr : Poly R r⁻¹ := by
    refine ((poly_charge (finrank ℝ (Flat d)) hk hk
      ((Poly.const R 4).mul (hk.pow 2))).mul hm).congr ?_
    exact Eventually.of_forall fun i ↦ by simp [r,firstCharge,div_eq_mul_inv,mul_comm]
  have hl : Poly R L := by
    exact (((Poly.const R 4).mul hk).mul hr).congr
      (Eventually.of_forall fun i ↦ by simp [L,div_eq_mul_inv])
  have ht : Poly R t⁻¹ := by
    refine ((poly_charge (finrank ℝ (Row d)) hl ((Poly.const R 3).mul (hl.pow 2))
      ((Poly.const R 2).mul (poly_price hl))).mul hm).congr ?_
    exact Eventually.of_forall fun i ↦ by simp [t,nextCharge,div_eq_mul_inv,mul_comm]
  have he := ((Poly.const R 4).mul (((Poly.const R 1).add hl).pow 2)).mul ((hr.mul ht).pow 2)
  refine (he.pow 2).congr (Eventually.of_forall fun i ↦ ?_)
  change (4*(1+L i)^2 * ((r i)⁻¹ * (t i)⁻¹)^2)^2 =
    (((r i*t i)^2/(4*(1+L i)^2))^2)⁻¹
  conv_rhs =>
    rw [← inv_pow,inv_div,div_eq_mul_inv,← inv_pow,mul_inv]

theorem cutoff_pos (d : ℕ) {μ : ℝ} (hk : 10 ≤ K) (hm : 0 < μ) :
    0 < cutoff d K μ := by
  have hp : 0 < K := by linarith
  have hr : 0 < μ / firstCharge d K :=
    div_pos hm (charge_pos _ hk (by linarith) (by positivity))
  let L := 4*K/(μ / firstCharge d K)
  have hl : 0 < L := by unfold L; positivity
  have ha : 0 < nextCharge d L := by
    have he : 0 < price L := by unfold price; positivity
    unfold nextCharge charge tariff; positivity
  change 0 < ((μ / firstCharge d K * (μ / nextCharge d L))^2/(4*(1+L)^2))^2
  positivity

theorem unit_of_cutoff (d : ℕ) (hk : Poly R k) (hm : Poly R m⁻¹)
    (he : ∀ᶠ i in R.l, 10 ≤ k i ∧ 0 < m i ∧ cutoff d (k i) (m i) < f i) :
    UnitAt W 0 f := by
  have hf := he.mono fun i h ↦ (cutoff_pos d h.1 h.2.1).trans h.2.2
  refine ⟨hf.mono fun i h ↦ h.ne', (poly_cutoff d hk hm).mono ?_⟩
  filter_upwards [he] with i hi
  have hp := cutoff_pos d hi.1 hi.2.1
  simp only [normalized,Pi.inv_apply,zpow_zero,div_one,
    abs_of_pos (inv_pos.mpr hp),abs_of_pos (inv_pos.mpr (hp.trans hi.2.2))]
  simpa only [one_div] using one_div_le_one_div_of_le hp hi.2.2.le

end Select

end RobustWave
