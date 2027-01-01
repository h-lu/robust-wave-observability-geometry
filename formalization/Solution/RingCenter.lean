module

public import Solution.RingMultiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A neighborhood of the middle mode on the initial slice, with a radius proportional to the inverse oscillation scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

def middlePoint (j : Fin d) (a : Vec d) (L : ℝ) := a + (14*L) • axis j

def initial (i : Fin d) (a : Vec d) (b L : ℝ) (x : Vec d) :=
  unpol (place i a b L (-b,x))

theorem middle_radius (hL : 0 < L) (h : i ≠ j) (a : Vec d) :
    radius i (middlePoint j a L-a) = 14*L := by
  apply (sq_eq_sq₀ (radius_nonneg _ _) (by positivity)).mp
  rw [radius_sq,middlePoint,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  simp [show ‖axis j‖ = 1 by simp [axis],axis_apply,h]

theorem middle_place (hL : 0 < L) (h : i ≠ j) (a : Vec d) (b : ℝ) :
    place i a b L (-b,middlePoint j a L) = (4*L,0,0) := by
  simp only [place,Function.comp_apply,move,rotate,sweep,middle_radius hL h]
  simp [middlePoint,axis_apply,h]
  ring

theorem middle_initial (hL : 0 < L) (h : i ≠ j) (a : Vec d) (b : ℝ) :
    initial i a b L (middlePoint j a L) = (4*L,0,0) := by
  rw [initial,middle_place hL h,unpol,show coord (4*L,0,0) = ((4*L : ℝ) : ℂ) from rfl,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.arg_ofReal_of_nonneg (by positivity)]

theorem place_reg (h : 0 < radius i (z.2-a)) (b L : ℝ) :
    ContDiffAt ℝ ∞ (place i a b L) z :=
  (move_carries (10*L) er).1.contDiffAt.comp z (rotate_reg h b)

theorem initial_reg (h : 0 < radius i (x-a))
    (hs : coord (place i a b L (-b,x)) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (initial i a b L) x := by
  have hp := place_reg (z := (-b,x)) h b L
  have hh := (unpol_reg hs).comp (-b,x) hp
  have hm : ContDiffAt ℝ ∞ (fun y : Vec d ↦ (-b,y)) x := contDiffAt_const.prodMk contDiffAt_id
  exact hh.comp (f := fun y : Vec d ↦ (-b,y)) x hm

theorem middle_reg (hL : 0 < L) (h : i ≠ j) (a : Vec d) (b : ℝ) :
    ContDiffAt ℝ ∞ (initial i a b L) (middlePoint j a L) := by
  have hr : 0 < radius i (middlePoint j a L-a) := by rw [middle_radius hL h]; positivity
  have hs : coord (place i a b L (-b,middlePoint j a L)) ∈ Complex.slitPlane := by
    rw [middle_place hL h,Complex.mem_slitPlane_iff]
    exact Or.inl (show 0 < 4*L by positivity)
  exact initial_reg hr hs

open Metric in
theorem middle_ball (hL : 0 < L) (hM : 0 < M) (h : i ≠ j) (a : Vec d) (b : ℝ) :
    ∃ ε > 0, ∀ T : ℝ, 1 ≤ T → ∀ x ∈ ball (middlePoint j a L) (ε/T),
      |(initial i a b L x).1-4*L| < L/T/4 ∧ |(initial i a b L x).2.1| < 1/(M*T) := by
  have hd := (middle_reg hL h a b).differentiableAt (by simp)
  obtain ⟨C,hC,hb⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hb.bound
  let ε := min r (min (L/4/C) (1/M/C))
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : C*ε ≤ L/4 := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : C*ε ≤ 1/M := by
    rw [mul_comm,← le_div_iff₀ hC]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,fun T hT y hy ↦ ?_⟩
  have ht := zero_lt_one.trans_le hT
  rw [mem_ball] at hy
  have h₃ : dist y (middlePoint j a L) < r :=
    hy.trans_le ((div_le_self hε.le hT).trans (min_le_left _ _))
  have hh := he (mem_ball.mpr h₃)
  rw [dist_eq_norm] at hy
  have hh' := lt_of_le_of_lt hh (mul_lt_mul_of_pos_left hy hC)
  simp only [middle_initial hL h,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,
    Real.norm_eq_abs,max_lt_iff] at hh'
  rw [← mul_div_assoc] at hh'
  constructor
  · exact hh'.1.trans_le ((div_le_div_of_nonneg_right h₁ ht.le).trans_eq (by ring))
  · exact hh'.2.1.trans_le ((div_le_div_of_nonneg_right h₂ ht.le).trans_eq (by ring))

open Metric in
theorem amplitude_ball (hL : 0 < L) (hM : 0 < M) (h : i ≠ j) (a : Vec d) (b : ℝ)
    {k K : ℝ} (hg : GeoBounds d L k K) :
    ∃ ε > 0, ∀ {P A B T D : ℝ} {p : Tone} {u : Cyl → ℝ},
      Annulus P A B L M T D p u → 1 ≤ T → ∀ x ∈ ball (middlePoint j a L) (ε/T),
        x ∈ active i a L ∧ k/2 ≤ |spun i a b L u (-b,x)| := by
  obtain ⟨ε,hε,he⟩ := middle_ball hL hM h a b
  refine ⟨ε,hε,fun {P A B T D p u} H hT x hx ↦ ?_⟩
  obtain ⟨hr,ha⟩ := he T hT x hx
  have hm : x ∈ active i a L := by
    change (initial i a b L x).1 ∈ Icc L (7*L)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hr
    have := div_le_self hL.le hT
    exact ⟨by linarith,by linarith⟩
  refine ⟨hm,?_⟩
  have ht := zero_lt_one.trans_le hT
  have hp : |p.phase (initial i a b L x)| ≤ 1 := by
    have hh : (initial i a b L x).2.2 = 0 := neg_add_cancel b
    rw [Tone.phase,hh,mul_zero,add_zero,abs_mul]
    exact (mul_le_mul H.ctrl.angle ha.le (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp)
  have hc : 1/2 ≤ cos (p.phase (initial i a b L x)) := by
    have h' := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at h'
    exact le_trans (by linarith) Real.one_sub_sq_div_two_le_cos
  have hd : k ≤ density d (radii i a L x) := (hg.bound _ (active_range hm)).1
  rw [spun_apply,abs_mul,abs_of_pos (density_pos _ _)]
  change k/2 ≤ density d (radii i a L x) * |u (initial i a b L x)|
  rw [H.center _ hr,div_eq_mul_one_div]
  exact mul_le_mul hd (hc.trans (le_abs_self _)) (by norm_num) (density_pos _ _).le

end Layers

end RobustWave
