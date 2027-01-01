module

public import Solution.ConeContraction

/-! The special trace-free diagonal and mixed motions imply every expansion inequality in the coefficient selection argument. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}

variable {M : ℝ} {j k : Jet d} {w : Row d}

def Motion (M : ℝ) (w : Row d) (y : Flat d) (j : Jet d) : Prop :=
  j.1 = w ∧ ∀ z, j.2 z = turn y z + valueBend M w.1 z

theorem Motion.q (he : Motion M w y (j-k)) :
    turn y (flipT j.1.2) = (1/2:ℝ) • ((reading j).q - (reading k).q) -
      valueBend M w.1 (flipT j.1.2) - k.2 (flipT w.2) := by
  have hw : j.1.2 - k.1.2 = w.2 := congrArg Prod.snd he.1
  have hh : j.2 (flipT j.1.2) - k.2 (flipT j.1.2) =
      turn y (flipT j.1.2) + valueBend M w.1 (flipT j.1.2) := he.2 _
  rw [← hw,flip_sub,map_sub]
  unfold reading; dsimp only
  rw [← smul_sub,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,
    eq_sub_iff_add_eq.mpr hh.symm]
  abel

def fee (K : ℝ) := 13*(1+K^2+K)

theorem Motion.expand (hd : 2 ≤ d) (he : Motion M w y (j-k)) (hn : (reading j).NearNull)
    (hM : |M| ≤ K) (hj : ‖j‖ ≤ K) (hk : ‖k‖ ≤ K) :
    ‖y‖ * |(reading j).p.1| ≤ fee K * (‖(reading j).q - (reading k).q‖ + ‖w‖) := by
  have hp := (abs_nonneg M).trans hM
  apply (turn_cone hd hn y).trans
  change 13*‖turn y (flipT j.1.2)‖ ≤ _
  rw [he.q]
  have hu : ‖valueBend M w.1 (flipT j.1.2)‖ ≤ K * ‖w‖ * K := by
    apply (valueBend_bound ..).trans
    rw [flip_norm]
    exact mul_le_mul (mul_le_mul hM (by simpa using norm_fst_le w) (abs_nonneg _) hp)
      ((norm_snd_le j.1).trans ((norm_fst_le j).trans hj)) (norm_nonneg _) (by positivity)
  have hv : ‖k.2 (flipT w.2)‖ ≤ K * ‖w‖ :=
    (k.2.le_opNorm _).trans (mul_le_mul ((norm_snd_le k).trans hk)
      (by rw [flip_norm]; exact norm_snd_le w) (norm_nonneg _) hp)
  have he' : ‖(1/2:ℝ) • ((reading j).q - (reading k).q)‖ ≤
      ‖(reading j).q - (reading k).q‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add he' hu)) hv)) (by norm_num : (0:ℝ) ≤ 13)).trans
  unfold fee
  linarith [mul_nonneg (add_nonneg (sq_nonneg K) hp)
    (norm_nonneg ((reading j).q - (reading k).q)),norm_nonneg w]

structure Lift (M K : ℝ) (A : (I → ℝ) → Jet d) where
  cont : Continuous A
  norm : ∀ u ∈ cube I, ‖A u‖ ≤ K
  move : Row d → Flat d → I → ℝ
  cost : ∀ x y i, |move x y i| ≤ K * max ‖x‖ ‖y‖
  add : ∀ x y x' y', move x y - move x' y' = move (x-x') (y-y')
  effect : ∀ u v x y, u-v = move x y → Motion M x y (A u - A v)

def Lift.drive {A : (I → ℝ) → Jet d} (D : Lift M K A) (hd : 2 ≤ d) (hM : |M| ≤ K) :
    Drive (fee K) (fun u ↦ reading (A u)) where
  rowCont := D.cont.fst
  qCont := reading_cont.comp D.cont
  push := D.move
  cost x y i := (D.cost x y i).trans (mul_le_mul_of_nonneg_right
    (by unfold fee; nlinarith [(abs_nonneg M).trans hM]) (by positivity))
  add := D.add
  first u _ v _ x y he := (D.effect u v x y he).1
  expand u hu v hv x y he hn := (D.effect u v x y he).expand hd hn hM
    (D.norm u hu) (D.norm v hv)

end Select

end RobustWave
