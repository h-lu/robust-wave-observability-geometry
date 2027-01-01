module

public import Solution.StarEnvelope

/-! A unit velocity with the prescribed slope. The transverse sign is chosen before applying the intermediate value theorem. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real
variable {d : ℕ} {K O D : Set (Vec d)} {p v w x y : Vec d}
    {a b c q r s t : ℝ}

open scoped InnerProductSpace
open Submodule Module

theorem perpendicular (hd : 2 ≤ d) (hv : ‖v‖ = 1) (x : Vec d) :
    ∃ u : Vec d, ‖u‖ = 1 ∧ ⟪v,u⟫ = 0 ∧ ⟪x,u⟫ ≤ 0 := by
  have hv' : v ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
  have hh := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv',show finrank ℝ (Vec d) = d by simp [Vec]] at hh
  have : Nontrivial ↥(ℝ ∙ v)ᗮ := Module.finrank_pos_iff.mp
    (show 0 < finrank ℝ ↥(ℝ ∙ v)ᗮ by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : ↥(ℝ ∙ v)ᗮ)
  have hw₀ : (w : Vec d) ≠ 0 := fun h ↦ hw (Subtype.ext h)
  have hw₁ : ⟪v,(w:Vec d)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp w.property
  let u := NormedSpace.normalize (w:Vec d)
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hw₀
  have he : ⟪v,u⟫ = 0 := by simp [u,NormedSpace.normalize,real_inner_smul_right,hw₁]
  rcases le_total ⟪x,u⟫ 0 with h|h
  · exact ⟨u,hu,he,h⟩
  · exact ⟨-u,by simpa,by simp [he],by simp [h]⟩

def alongCircle (v w : Vec d) (s : ℝ) := s • v + √(1-s^2) • w

theorem circle (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫ = 0)
    (ht : t ∈ Icc 0 1) : ‖alongCircle v w t‖ = 1 ∧ ⟪v,alongCircle v w t⟫ = t := by
  have ht' : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  constructor
  · have hs : ‖alongCircle v w t‖^2 = 1 := by
      rw [alongCircle,norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,
        real_inner_smul_right,hvw,hv,hw,Real.norm_eq_abs,Real.norm_eq_abs,
        mul_one,mul_one,sq_abs,sq_abs,sq_sqrt ht']
      ring
    nlinarith [norm_nonneg (alongCircle v w t)]
  · rw [alongCircle,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      hvw,real_inner_self_eq_norm_sq,hv]
    ring

def slopeAt (v x : Vec d) (c q : ℝ) (w : Vec d) :=
  q*⟪v,w⟫ + 2*c*(⟪x,w⟫-⟪v,x⟫*⟪v,w⟫)

theorem tangent (hd : 2 ≤ d) (hv : ‖v‖ = 1) (x : Vec d) (hc : 0 < c) (hq : 1 < q) :
    ∃ w : Vec d, ‖w‖ = 1 ∧ slopeAt v x c q w = 1 ∧ 1/q ≤ ⟪v,w⟫ := by
  obtain ⟨u,hu,he,hn⟩ := perpendicular hd hv x
  let f := fun t ↦ slopeAt v x c q (alongCircle v u t)
  have hf : Continuous f := by unfold f slopeAt alongCircle; fun_prop
  have h₀ := zero_lt_one.trans hq
  have hq' : 1/q ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one h₀).mpr hq.le⟩
  have hlo : f (1/q) ≤ 1 := by
    unfold f slopeAt
    rw [(circle hv hu he hq').2,mul_one_div,div_self h₀.ne']
    apply add_le_of_nonpos_right
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    rw [alongCircle,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm x v]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg (1-(1/q)^2)) hn]
  have hhi : 1 ≤ f 1 := by
    simp [f,slopeAt,alongCircle,hv,real_inner_comm x v,hq.le]
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc hq'.2 hf.continuousOn ⟨hlo,hhi⟩
  obtain ⟨h₁,h₂⟩ := circle hv hu he (show t ∈ Icc (0:ℝ) 1 from ⟨hq'.1.trans ht.1,ht.2⟩)
  exact ⟨_,h₁,hft,ht.1.trans_eq h₂.symm⟩

theorem curvature (hc : 0 < c) (hr : r ∈ Ioc (0:ℝ) 1) (ht : 1/(1+r) ≤ t) :
    0 < 12*c*r*t^2 - 2*c*(1-t^2) := by
  have hp := hr.1
  have hu := (div_le_iff₀ (by positivity : 0 < 1+r)).mp ht
  have ht' : 0 < t := (by positivity : 0 < 1/(1+r)).trans_le ht
  have hq : (1+r)^2 < 1+6*r := by nlinarith [hr.2]
  have h₂ := mul_lt_mul_of_pos_right hq (sq_pos_of_pos ht')
  have h₃ := pow_le_pow_left₀ zero_le_one hu 2
  have h₄ : 1 < (1+6*r)*t^2 := by nlinarith only [h₂,h₃]
  linarith [mul_lt_mul_of_pos_left h₄ hc]

end StarFront

end RobustWave
