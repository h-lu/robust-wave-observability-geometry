module

public import Solution.MiddleTaylor

/-! Volume scaling of the space section of the cone. The factor r after taking the L² norm is valid in every dimension at least two, including dimension two. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Endpoint
open Lorentz Metric
variable {d n : ℕ} {Ω K : Set (Vec d)} {b M t r : ℝ} {p : Vec d} {z : ℝ × Vec d}
    {hΩ : SmoothDomain Ω}

open Core
variable {φ : Vec d → Vec n} {u : Vec d → Vec n}

theorem ball_scale (hd : 2 ≤ d) (p : Vec d) (hr : 0 < r) (hs : 2*r ≤ 1) :
    volume.real (ball p (2*r)) ≤ (2*r)^2 * volume.real (ball (0 : Vec d) 1) := by
  rw [Measure.real_def,Measure.addHaar_ball_of_pos _ _ (by positivity),finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hs hd) measureReal_nonneg

theorem test_size (hΩ : SmoothDomain Ω) (hφ : Continuous φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Vec d, ∀ r : ℝ, 0 < r → 2*r ≤ 1 →
      l2 ((flat Ω).vol.restrict (ball p (2*r))) φ ≤ D * r := by
  obtain ⟨A,hA⟩ := hΩ.admissible.2.1.exists_bound_of_continuousOn hφ.continuousOn
  let L := volume.real (ball (0 : Vec d) 1)
  have hl : 0 ≤ L := measureReal_nonneg
  refine ⟨2*Real.sqrt (L*A^2),by positivity,?_⟩
  intro p r hr hs
  let ν := (flat Ω).vol.restrict (ball p (2*r))
  have := hΩ.volumeFacts.finite
  have hi := (hΩ.volumeFacts.memLp hφ.continuousOn 2).restrict (ball p (2*r))
  have hg : ν.real univ ≤ (2*r)^2 * L := by
    rw [Measure.real_def,Measure.restrict_apply_univ]
    apply le_trans _ (ball_scale hΩ.1 p hr hs)
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (Measure.restrict_le_self _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [l2_sq hi]
  refine le_trans (b := ∫ _x, A^2 ∂ν) (integral_mono_ae hi.norm.integrable_sq
    (integrable_const _) ?_) ?_
  · filter_upwards [ae_restrict_of_ae hΩ.volumeFacts.ae_mem] with x hx
    exact pow_le_pow_left₀ (norm_nonneg _) (hA x hx) 2
  rw [integral_const,smul_eq_mul,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right hg (sq_nonneg A)).trans_eq (by ring)

theorem local_pair (hΩ : SmoothDomain Ω) (g : Core hΩ.admissible n) (hu : MemLp u 2 (flat Ω).vol)
    (hr : u =ᵐ[(flat Ω).vol.restrict ((flat Ω).D \ ball p (2*r))] 0) :
    |∫ x, ⟪u x,g.rep x⟫ ∂(flat Ω).vol| ≤
      l2 (flat Ω).vol u * l2 ((flat Ω).vol.restrict (ball p (2*r))) g.rep := by
  have hs : MeasurableSet ((flat Ω).D \ ball p (2*r)) :=
    hΩ.admissible.2.1.measurableSet.diff measurableSet_ball
  have he := (ae_restrict_iff' hs).mp hr
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := ball p (2*r)) (by
    filter_upwards [hΩ.volumeFacts.ae_mem,he] with x hx h₁ h₂
    simp [h₁ ⟨hx,h₂⟩])]
  have h₁ := hu.restrict (ball p (2*r))
  have h₂ := (g.test.memLp hΩ.volumeFacts).restrict (ball p (2*r))
  rw [pair_L2 h₁.coeFn_toLp.symm h₂.coeFn_toLp.symm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [← l2_eq_norm h₁,← l2_eq_norm h₂]
  exact mul_le_mul_of_nonneg_right (l2_mono Measure.restrict_le_self hu) (l2_nonneg _ _)

end Endpoint

end RobustWave
