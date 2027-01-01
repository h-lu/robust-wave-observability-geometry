module

public import Solution.TangentJets

/-! Stability of the cone expansion under small errors of the transverse second derivative. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select

open Metric Real
open scoped NNReal
variable {d n : ℕ} {I J : Type*} {r s K L M : ℝ}
namespace Screen
variable (E : Vec n →ₗᵢ[ℝ] Vec d)


theorem cone_norm {r : Reading n} (hn : r.NearNull) : ‖flipT r.p‖ ≤ 2*|r.p.1| := by
  rw [flip_norm,Prod.norm_def,Real.norm_eq_abs]
  rw [Reading.NearNull,Reading.Q,form_self] at hn
  refine max_le (by linarith only [abs_nonneg r.p.1]) ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [hn,le_abs_self (‖r.p.2‖^2-r.p.1^2),sq_nonneg r.p.1]

theorem q_bound {j k : Jet n} {x : Row n} (hw : (j-k).1 = x) (hk : ‖k‖ ≤ K) :
    ‖(j-k).2 (flipT j.1.2)‖ ≤ ‖(reading j).q - (reading k).q‖ + K*‖x‖ := by
  have he : (j-k).2 (flipT j.1.2) = (1/2:ℝ) • ((reading j).q - (reading k).q) -
      k.2 (flipT x.2) := by
    rw [←hw,Prod.fst_sub,Prod.snd_sub,Prod.snd_sub,flip_sub,map_sub,sub_apply]
    simp only [reading,←smul_sub,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  exact (k.2.le_opNorm _).trans (mul_le_mul ((norm_snd_le k).trans hk)
    (by rw [flip_norm]; exact norm_snd_le x) (norm_nonneg _) ((norm_nonneg k).trans hk))

include E in
theorem expand (hd : 2 ≤ d) {j k : Jet n} {x : Row n} {y : Flat n}
    (hw : (j-k).1 = x)
    (he : ∀ z, ‖(j-k).2 z - middle d y z‖ ≤ max ‖x‖ ‖y‖ / 52 * ‖z‖)
    (hn : (reading j).NearNull) (hj : ‖j‖ ≤ K) (hk : ‖k‖ ≤ K) :
    ‖y‖ * |(reading j).p.1| ≤ 27*(1+K) * (‖(reading j).q - (reading k).q‖ + ‖x‖) := by
  have hu : |(reading j).p.1| ≤ K := by
    simpa only [Real.norm_eq_abs] using! (norm_fst_le j.1.2).trans
      ((norm_snd_le j.1).trans ((norm_fst_le j).trans hj))
  have hh : ‖(j-k).2 (flipT j.1.2) - middle d y (flipT j.1.2)‖ ≤
      (‖x‖+‖y‖) / 52 * (2*|(reading j).p.1|) :=
    (he _).trans (mul_le_mul (by gcongr; exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
      (cone_norm hn) (norm_nonneg _) (by positivity))
  rw [norm_sub_rev] at hh
  have hm := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (q_bound hw hk) hh)
  have hl := (lower E hd hn y).trans (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 13 by norm_num))
  have hp := (norm_nonneg k).trans hk
  linarith only [hl,mul_le_mul_of_nonneg_left hu (norm_nonneg x),
    norm_nonneg ((reading j).q - (reading k).q),norm_nonneg x,
    mul_nonneg hp (norm_nonneg ((reading j).q - (reading k).q))]

end Screen

end Select

end RobustWave
