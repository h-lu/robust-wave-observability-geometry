module

public import Solution.ClippedTransfer

/-! Both time-profile existence results for the paired comparison, with the original strict input bounds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}


variable {η b₁ : ℝ}

structure CloseTime (τ : TimeCost) (C b a η : ℝ) : Prop where
  fits : ∀ s ∈ J a, Fits τ C b η s
  middle : τ (0,0) < 0
  localize : ∀ s ∈ J a, ∀ t, τ (t,s) ≤ 0 → |t-s| < η

structure RisingTime (τ : TimeCost) (C b₁ t b η : ℝ) : Prop where
  fits : ∀ s ∈ Icc (-b) (t+b), Fits τ C b₁ η s
  middle : τ (0,-b) < 0
  increasing : ∀ s ∈ Icc (-b) (t+b), ∀ r, τ (r,s) ≤ 0 → fderiv ℝ τ (r,s) (0,1) < 0

theorem close_time (C : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∃ a > b, ∃ τ, CloseTime τ C b a η := by
  obtain ⟨P,hp,hp₀,a,ha,hh⟩ := Axes.near_exists C hb hη
  have hz : (0:ℝ) ∈ J a := by have := hb.trans ha; exact ⟨by linarith,by linarith⟩
  let f := fun s ↦ |P.f s|+2*(P.H s-P.w s)
  have hf : Continuous f := hp.f.continuous.abs.add
    (continuous_const.mul (hp.H.continuous.sub hp.w.continuous))
  obtain ⟨s,hs,hu⟩ := isCompact_Icc.exists_isMaxOn (s:=J a) ⟨0,hz⟩ hf.continuousOn
  obtain ⟨m,hm,hb'⟩ := exists_between (hh s hs).inside
  have hm' : 0 < m := lt_trans (by linarith [(hh s hs).narrow,abs_nonneg (P.f s)]) hm
  refine ⟨a,ha,P.clipped m b η,fun x hx ↦
    (hh _ hx).fits hp hm' hb' ((hu hx).trans_lt hm),?_,fun x hx _ ht ↦ (hh _ hx).localized ht⟩
  have h : (0:ℝ) < P.w 0^2 := sq_pos_of_pos (hh _ hz).positive
  rw [(P.clipped_eq 0 η hm' hb' (by simpa : |(0:ℝ)| < m)).eq_of_nhds]
  simp only [Axes.cost,hp₀,sub_self,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
  linarith

theorem increasing_time (C : ℝ) (ht : 0 < t) (hh : t < b₁) (hη : 0 < η) :
    ∃ b > (0:ℝ), ∃ τ, RisingTime τ C b₁ t b η := by
  obtain ⟨b,hb,P,hp,h⟩ := Axes.far_exists C _ hh hη
  refine ⟨b,hb,P.cost,fun _ hs ↦ (h _ hs).fits hp,?_,fun _ hs _ hz ↦ (h _ hs).derivative hp hz⟩
  have he := h (-b) ⟨le_rfl,by linarith⟩
  have hpos := sq_pos_of_pos he.positive
  simp only [Axes.cost,he.center,sub_self,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
  linarith

end Profile

end RobustWave
