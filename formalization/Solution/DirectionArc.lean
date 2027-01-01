module

public import Solution.QuarticJets

/-! Rational arcs on the unit sphere, including antipodal endpoints. Only their initial segment is used for actual directions. -/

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
variable {v e : Vec d}

structure Arc (v e : Vec d) where
  w : Vec d
  a : ℝ
  hv : ‖v‖ = 1
  he : ‖e‖ = 1
  hw : ‖w‖ = 1
  ha : a ∈ Icc (0:ℝ) 1
  hvw : ⟪v,w⟫ = a
  hew : ⟪e,w⟫ = a
  hve : ⟪v,e⟫ = 2*a^2-1

theorem arc_exists (hd : 2 ≤ d) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) : Nonempty (Arc v e) := by
  have h : ‖v+e‖^2 = 2+2*⟪v,e⟫ := by rw [norm_add_sq_real,hv,he]; ring
  by_cases hx : v+e = 0
  · obtain ⟨w,hw,hw',_⟩ := StarFront.perpendicular hd hv e
    refine ⟨⟨w,0,hv,he,hw,⟨le_rfl,zero_le_one⟩,hw',?_,?_⟩⟩
    · rw [eq_neg_of_add_eq_zero_right hx,inner_neg_left,hw',neg_zero]
    · rw [hx,norm_zero] at h; linarith
  have hn := norm_pos_iff.mpr hx
  have hl : (‖v+e‖)⁻¹ * (1+⟪v,e⟫) = ‖v+e‖/2 := by
    field_simp; linarith
  refine ⟨⟨NormedSpace.normalize (v+e),‖v+e‖/2,hv,he,
    NormedSpace.norm_normalize hx,⟨by positivity,by linarith [norm_add_le v e]⟩,?_,?_,?_⟩⟩
  · rw [NormedSpace.normalize,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hv,
      one_pow,hl]
  · rw [NormedSpace.normalize,real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,he,
      one_pow,real_inner_comm v e,add_comm _ (1:ℝ),hl]
  · linarith

def arc (hd : 2 ≤ d) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) := (arc_exists hd hv he).some

namespace Arc
variable (C : Arc v e)

def den (s : ℝ) := (1-s)^2 + s^2 + 2*s*(1-s)*C.a

def num (s : ℝ) := (1-s)^2 • v + s^2 • e + (2*s*(1-s)) • C.w

def dir (s : ℝ) := (C.den s)⁻¹ • C.num s

theorem num_sq (s : ℝ) : ‖C.num s‖^2 = C.den s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [num,den,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,C.hvw,C.hew,C.hve,(real_inner_comm v e).trans C.hve,(real_inner_comm v C.w).trans C.hvw,
    (real_inner_comm e C.w).trans C.hew]
  simp only [real_inner_self_eq_norm_sq,C.hv,C.he,C.hw]
  ring

theorem den_bounds (hs : s ∈ Icc (0:ℝ) 1) : 1/2 ≤ C.den s ∧ C.den s ≤ 1 := by
  have ht : 0 ≤ 2*s*(1-s) := by nlinarith [hs.1,hs.2]
  unfold den
  constructor
  · nlinarith [mul_nonneg ht C.ha.1,sq_nonneg (2*s-1)]
  · nlinarith [mul_le_of_le_one_right ht C.ha.2]

theorem unit (hs : s ∈ Icc (0:ℝ) 1) : ‖C.dir s‖ = 1 := by
  have hp : 0 < C.den s := by linarith [(C.den_bounds hs).1]
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  have he : ‖C.num s‖ = C.den s := by
    nlinarith [C.num_sq s,norm_nonneg (C.num s)]
  rw [he,inv_mul_cancel₀ hp.ne']

theorem near (hs : s ∈ Icc (0:ℝ) 1) : dist (C.dir s) v ≤ 12*s := by
  have hp : 0 < C.den s := by linarith [(C.den_bounds hs).1]
  have hh := hs.1
  have hq := sub_nonneg.mpr hs.2
  have he : C.num s - C.den s • v =
      s^2 • (e-v) + (2*s*(1-s)) • (C.w - C.a • v) := by
    unfold num den; module
  have hv : ‖e-v‖ ≤ 2 := by linarith [norm_sub_le e v,C.he,C.hv]
  have hw : ‖C.w - C.a • v‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg C.ha.1,C.hw,C.hv]; linarith [C.ha.2]
  rw [dist_eq_norm,dir,show (C.den s)⁻¹ • C.num s - v =
      (C.den s)⁻¹ • (C.num s - C.den s • v) by
    rw [smul_sub,inv_smul_smul₀ hp.ne'],norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s),
    abs_of_nonneg (by positivity : 0 ≤ 2*s*(1-s))]
  nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg s),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*s*(1-s)),
    mul_le_mul_of_nonneg_right (C.den_bounds hs).1 hh]

end Arc

end Select

end RobustWave
