module

public import Solution.ProfileControl

/-! Polynomial derivative bounds for the carrier and rapid decay of the final transport factor along a varying scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {P : Track d (Vec d) W}
  {K N : ι → ℝ} {p c : ι → Flat d} {v : ι → Vec d}
  {F G : ι → Flat d → ℂ}

open Aperture StarFront

theorem poly_pair (hp : Poly R (fun i ↦ ‖p i‖)) (u : Flat d) :
    Poly R (fun i ↦ pairing (p i) u) := by
  apply (hp.mul (Poly.const R (|u.1| + ‖u.2‖))).mono
  apply Eventually.of_forall
  intro i
  unfold pairing
  rw [Pi.mul_apply,mul_add]
  apply le_trans _ (le_abs_self _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,← norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (norm_fst_le _) (abs_nonneg _)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_snd_le _) (norm_nonneg _))

theorem carrier_poly (P : Track d (Vec d) W) (hp : Poly R (fun i ↦ ‖p i‖)) :
    CJets P 0 false (fun i ↦ carrier (p i)) := by
  have hs := Eventually.of_forall (f := R.l) fun i ↦ carrier_reg (p i)
  have hv : Grade W 0 false (sample P (fun i ↦ carrier (p i))) := by
    apply (Grade.const W 1).congr
    exact Eventually.of_forall fun i ↦ (Complex.norm_exp_ofReal_mul_I _).symm
  intro m
  induction m with
  | zero => exact CBound.start hs hv
  | succ m ih =>
    apply CBound.grow hs hv
    intro u
    apply (((CJets.constant P (poly_pair hp u)).mul
      (CJets.fixed P (contDiff_const (c := Complex.I)))) m |>.mul ih).congr
    exact Eventually.of_forall fun i ↦ (carrier_D (p i) u).symm

def ratio (K t : ℝ) := K^2/(2*(-t))

theorem ratio_small {K t : ℝ} (hK : 1 ≤ K) (ht : K^4 ≤ -t) :
    |ratio K t| ≤ K⁻¹ := by
  have h : 0 < K := by linarith
  have hp : 0 < -t := lt_of_lt_of_le (by positivity) ht
  rw [ratio,abs_of_pos (by positivity),div_le_iff₀ (by positivity),le_inv_mul_iff₀ h]
  have he : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by norm_num)
  linarith

theorem rapid_ratio (d : ℕ) (hK : ∀ᶠ i in R.l, R.ρ i ≤ K i)
    (ht : ∀ᶠ i in R.l, K i ^ 4 ≤ -(p i).1) :
    Rapid R (fun i ↦ (ratio (K i) (p i).1) ^ order d (K i)) := by
  have hL := tendsto_atTop_mono' R.l hK R.large
  intro j
  filter_upwards [hK,ht,R.one,(order_large d |>.comp hL).eventually
    (eventually_ge_atTop (-j).toNat)] with i hk hp h hi
  change (-j).toNat ≤ order d (K i) at hi
  have hr := ratio_small (h.trans hk) hp
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) (hr.trans
    (inv_anti₀ (by linarith : 0 < R.ρ i) hk)) _).trans ?_
  rw [inv_pow,← zpow_natCast,← zpow_neg]
  exact zpow_le_zpow_right₀ h (by omega)

end Packet

end RobustWave
