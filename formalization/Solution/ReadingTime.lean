module

public import Solution.DivergentLower

/-! Bounds for the time component of the contracted second jet, including the singular-gradient case. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Lorentz.Repair Packet
variable {ι : Type*} {R : Scale ι} {W : Weight R} {d : ℕ}
    {j : ι → Jet d} {F : ι → Reading d} {b : ι → ℝ}

theorem poly_p (hj : Poly R (fun i ↦ ‖j i‖)) : Poly R (fun i ↦ ‖(reading (j i)).p‖) := by
  apply hj.mono
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  exact (norm_snd_le (j i).1).trans (norm_fst_le _)

theorem bound_q (j : Jet d) : ‖(reading j).q‖ ≤ 2*‖j‖*‖(reading j).p‖ := by
  change ‖(2:ℝ) • j.2 (flipT j.1.2)‖ ≤ 2*‖j‖*‖j.1.2‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (j.2.le_opNorm _).trans
  rw [flip_norm]; gcongr
  exact norm_snd_le _

theorem q_time (hj : Poly R (fun i ↦ ‖j i‖)) :
    Poly R (fun i ↦ (reading (j i)).q.1) := by
  apply (((Poly.const R 2).mul hj).mul (poly_p hj)).mono
  filter_upwards with i
  rw [←Real.norm_eq_abs]
  exact (norm_fst_le _).trans ((bound_q _).trans (le_abs_self _))

theorem q_small (hj : Poly R (fun i ↦ ‖j i‖)) (hp : Rapid R
    (fun i ↦ ‖(reading (j i)).p‖)) :
    Rapid R (fun i ↦ (reading (j i)).q.1) := by
  apply (((Poly.const R 2).mul hj).mul_rapid hp).mono
  filter_upwards with i
  rw [←Real.norm_eq_abs]
  exact (norm_fst_le _).trans ((bound_q _).trans (le_abs_self _))

theorem p_small (hq : Rapid R (fun i ↦ (F i).Q)) (ht : Rapid R (fun i ↦ (F i).p.1)) :
    Rapid R (fun i ↦ ‖(F i).p‖) := by
  apply small_square ((sq_decay ht).add (hq.mono
    (show ∀ᶠ i in R.l, |(|(F i).Q|)| ≤ |(F i).Q| from by simp)))
  filter_upwards with i
  rw [Prod.norm_def,Pi.add_apply,Real.norm_eq_abs]
  rcases le_total |(F i).p.1| ‖(F i).p.2‖ with h|h
  · rw [max_eq_right h]
    apply le_trans _ (add_le_add_right (le_abs_self _) _)
    rw [Reading.Q,form_self]; linarith
  rw [max_eq_left h,sq_abs]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem cone_inequality (x : Reading d) :
    2*x.q.1*x.p.1*x.S - x.q.1^2*x.Q ≤ x.p.1^2*x.Z := by
  have h := x.residual_sq (x.q.1 / x.p.1)
  by_cases hp : x.p.1 = 0
  · rw [hp]; simp only [Reading.Q,form_self,hp]; nlinarith [sq_nonneg (x.q.1*‖x.p.2‖)]
  rw [form_self,show (x.residual (x.q.1/x.p.1)).1 = 0 by
    simp [Reading.residual,div_mul_cancel₀ _ hp],zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  have h' := (sq_nonneg _).trans_eq h
  field_simp at h'
  rw [le_div_iff₀ (sq_pos_of_ne_zero hp),zero_mul] at h'
  linarith

end Select

end RobustWave
