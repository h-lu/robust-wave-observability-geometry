module

public import Solution.NormalizedReading

/-! Trace-free Hessian shifts. In dimension d≥2 the time and space mixed rows and a single diagonal pattern give a uniform inverse on the almost null cone. -/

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

def turn (y x : Flat d) : Flat d :=
  ((d:ℝ)*y.1*x.1 + ⟪y.2,x.2⟫,x.1 • y.2 + y.1 • x.2)

theorem turn_id (y x : Flat d) :
    y.1*((d:ℝ)*x.1^2-‖x.2‖^2) = x.1*(turn y x).1 - ⟪(turn y x).2,x.2⟫ := by
  simp only [turn,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]; ring

theorem turn_lower (hd : 2 ≤ d) (hx : 2*‖x.2‖^2 ≤ 3*x.1^2) (y : Flat d) :
    ‖y‖ * |x.1| ≤ 13*‖turn y x‖ := by
  by_cases h : x.1 = 0
  · rw [h,abs_zero,mul_zero]; positivity
  have hh := abs_pos.mpr h
  have hm : ‖x.2‖ ≤ 2*|x.1| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]; nlinarith
  have he : x.1^2/2 ≤ (d:ℝ)*x.1^2-‖x.2‖^2 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg x.1)]
  have hs : |y.1| * (x.1^2/2) ≤ |x.1| * ‖turn y x‖ + ‖turn y x‖ * (2*|x.1|) := by
    apply (mul_le_mul_of_nonneg_left (he.trans (le_abs_self _)) (abs_nonneg y.1)).trans
    rw [← abs_mul,turn_id]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by simpa using (norm_fst_le (turn y x))) hh.le)
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le _) hm (norm_nonneg _)
        (norm_nonneg _)))
  have h₀ : |y.1| * |x.1| ≤ 6*‖turn y x‖ := by
    apply le_of_mul_le_mul_right _ hh
    rw [mul_assoc,← pow_two,sq_abs]; linarith
  have h₁ : ‖y.2‖ * |x.1| ≤ 13*‖turn y x‖ := by
    have hj := norm_sub_le (turn y x).2 (y.1 • x.2)
    rw [show (turn y x).2 - y.1 • x.2 = x.1 • y.2 by simp [turn],
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hj
    linarith [norm_snd_le (turn y x),mul_le_mul_of_nonneg_left hm (abs_nonneg y.1)]
  rw [Prod.norm_def,Real.norm_eq_abs,max_mul_of_nonneg _ _ hh.le]
  exact max_le (by linarith [norm_nonneg (turn y x)]) h₁

theorem turn_cone (hd : 2 ≤ d) {r : Reading d} (hn : r.NearNull) (y : Flat d) :
    ‖y‖ * |r.p.1| ≤ 13*‖turn y (flipT r.p)‖ := by
  unfold Reading.NearNull Reading.Q at hn
  rw [form_self] at hn
  have hh : 2*‖(flipT r.p).2‖^2 ≤ 3*(flipT r.p).1^2 := by
    unfold flipT; dsimp; rw [neg_sq]; linarith [le_abs_self (‖r.p.2‖^2-r.p.1^2)]
  simpa [flipT] using turn_lower hd hh y

def valueBend (M s : ℝ) (x : Flat d) : Flat d := (M*s*x.1,0)

theorem valueBend_bound (M s : ℝ) (x : Flat d) :
    ‖valueBend M s x‖ ≤ |M| * |s| * ‖x‖ := by
  simp only [valueBend,Prod.norm_def,norm_zero,Real.norm_eq_abs,
    abs_mul]
  exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)

end Select

end RobustWave
