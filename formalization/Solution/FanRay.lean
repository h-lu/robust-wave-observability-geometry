module

public import Solution.FanIncrease

/-! Uniform tangent segments for the maximum of the branches in spacetime. Either time sign is allowed on the middle slice. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

variable {K : Set (Vec d)} {b r : ℝ} {v w x : Vec d} {z : Flat d}

namespace Fan
variable (P : Fan K b)
def peak (z : Flat d) := |z.1| + P.level z.2

theorem cont : Continuous P.peak :=
  continuous_fst.abs.add ((Continuous.finset_sup'_apply P.nonempty (fun v _ ↦
    ((height_smooth P.a P.c v).comp (contDiff_id.sub contDiff_const)).continuous)).comp
      continuous_snd)

theorem lip (M : ℝ) : ∃ L : ℝ, 1 ≤ L ∧ ∀ z : Flat d, ‖z‖ ≤ M →
    ∀ y : Flat d, ‖y‖ ≤ M → |P.peak z - P.peak y| ≤ L * dist z y := by
  have hh (v : Vec d) : Sm (fun z : Flat d ↦ P.branch v z.2) :=
    (height_smooth P.a P.c v).comp (contDiff_snd.sub contDiff_const)
  choose L hL using fun v ↦ (hh v).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 M) (isCompact_closedBall ..)
  let L' := P.A.sup' P.nonempty L
  have ht (z y : Flat d) (hz : ‖z‖ ≤ M) (hy : ‖y‖ ≤ M) :
      P.peak z - P.peak y ≤ (1+L':ℝ) * dist z y := by
    obtain ⟨v,hv,he⟩ := P.active z.2
    have hd := (hL v).dist_le_mul z (by simpa) y (by simpa)
    rw [Real.dist_eq] at hd
    have hv' : (L v:ℝ) ≤ L' := by exact_mod_cast (Finset.le_sup' L hv)
    have ht := (abs_sub_abs_le_abs_sub z.1 y.1).trans
      (show |z.1-y.1| ≤ dist z y by rw [←Real.dist_eq,Prod.dist_eq]; exact le_max_left ..)
    unfold peak; rw [he]
    linarith [P.le_level y.2 hv,le_abs_self (P.branch v z.2 - P.branch v y.2),
      mul_le_mul_of_nonneg_right hv' (dist_nonneg (x := z) (y := y))]
  refine ⟨1+L',by simp,fun z hz y hy ↦ abs_sub_le_iff.mpr ⟨ht z y hz hy,?_⟩⟩
  rw [dist_comm]
  exact ht y z hy hz

def gainRate := P.c * factor P.c (b+3*P.a)/8
theorem gain_pos : 0 < P.gainRate := by
  have := P.depth
  unfold gainRate factor
  positivity

end Fan

namespace Deep
variable {P : Fan K b} (h : Deep P r)
include h

theorem spatial_ray (hd : 2 ≤ d) (hx : r/100 ≤ ‖x-P.p‖) (he : -b-P.a ≤ P.level x) :
    ∃ w : Vec d, ‖w‖ = 1 ∧ ∀ t : ℝ, |t| ≤ 1/(12*P.c) →
      P.level x - t + P.gainRate * t^2 ≤ P.level (x+t • w) := by
  obtain ⟨v,hv,hh⟩ := P.active x
  have hs := h.active hx hh
  have hu := (P.valid v hv).1
  have hc := P.depth
  obtain ⟨w,hw,hl,ht⟩ := tangent hd hu (x-P.p) hc
    (show 1 < 1+factor P.c ⟪v,x-P.p⟫ by unfold factor; linarith [exp_pos (-12*P.c*⟪v,x-P.p⟫)])
  have hb : ⟪v,x-P.p⟫ ≤ b+3*P.a := by
    rw [hh] at he
    have hh' := he.trans (upper hu hc (show 1 ≤ P.c*⟪v,x-P.p⟫ by linarith))
    linarith [mul_nonneg hc.le (sq_nonneg ‖x-P.p - ⟪v,x-P.p⟫ • v‖)]
  have hf : P.gainRate ≤ P.c * factor P.c ⟪v,x-P.p⟫/8 := by
    unfold Fan.gainRate factor
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (by linarith : -12*P.c ≤ 0))) hc.le) (by norm_num)
  refine ⟨w,hw,fun t h₁ ↦ ?_⟩
  apply le_trans _ (P.le_level _ hv)
  rw [hh,Fan.branch,Fan.branch,add_sub_right_comm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf (sq_nonneg _))).trans
    (raw_gain hc hu hw hs ht hl _ h₁)

theorem ray (hd : 2 ≤ d) (hx : r/100 ≤ ‖z.2-P.p‖)
    (ht : |z.1| ≤ b+P.a) (hz : 0 < P.peak z) :
    ∃ w : Vec d, ‖w‖ = 1 ∧ ∀ t : ℝ, |t| ≤ 1/(12*P.c) →
      P.peak z + P.gainRate * t^2 ≤ P.peak (z+t • (1,w)) := by
  obtain ⟨w,hw,hh⟩ := h.spatial_ray hd hx (by unfold Fan.peak at hz; linarith)
  rcases le_total 0 z.1 with ht'|ht'
  · refine ⟨w,hw,fun t h₁ ↦ ?_⟩
    simp only [Fan.peak,abs_of_nonneg ht',Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_one]
    linarith [hh t h₁,le_abs_self (z.1+t)]
  · refine ⟨-w,by simpa using hw,fun t h₁ ↦ ?_⟩
    have hu := hh (-t) (by simpa only [abs_neg] using h₁)
    rw [neg_sq,neg_smul] at hu
    simp only [Fan.peak,abs_of_nonpos ht',Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_one,smul_neg]
    linarith [neg_le_abs (z.1+t)]

end Deep

end StarFront

end RobustWave
