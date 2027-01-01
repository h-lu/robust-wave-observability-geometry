module

public import Solution.Below

/-! The four-unit comparison near the lower rim. At a positive maximum tangency forces the vertical velocity to be large. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace DiskUpper
open Metric
variable {W G : Set (Vec 2)} {F : Set (ℝ × Vec 2)} {z : ℝ × Vec 2} {x v : Vec 2}
    {b t H a : ℝ} {S : ℝ × Vec 2 → ℝ}
open scoped Real
variable (P : Frame W a) {y : Vec 2} {d r s u w : ℝ}

def Frame.lowerTest (t : ℝ) (z : ℝ × Vec 2) :=
  P.h/256 * (1 + (1+P.Z z.2) + (1+P.Z z.2)^2 - (1/4)*(z.1-t)^2) - P.Y z.2

theorem Frame.lower_along (t : ℝ) (z V : ℝ × Vec 2) :
    Along (P.lowerTest t) z V
      (P.h/256 * ((3+2*P.Z z.2)*P.Z V.2 - (z.1-t)/2*V.1) - P.Y V.2)
      (P.h/256 * (2*(P.Z V.2)^2 - V.1^2/2)) := by
  have hc := Along.const z V 1
  have hf := hc.add (Along.spatial P.Z z V)
  have hg := (Along.time z V).sub (Along.const z V t)
  have h := ((((hc.add hf).add hf.sq).sub (hg.sq.const_mul (1/4))).const_mul (P.h/256)).sub
    (Along.spatial P.Y z V)
  exact h.eq (by ring) (by ring)

theorem Frame.lower_excludes (D : Contact W b F) (hz : z ∈ F) (ht : z.1 ∈ Ioo (-b) b)
    (hu : |z.1-t| ≤ 4) (hy : 0 ≤ P.Y z.2) (hv : P.Z z.2 ≤ -1/2)
    (hm : IsLocalMaxOn (P.lowerTest t) F z) : False := by
  have h₁ : -1 ≤ P.Z z.2 := by linarith [P.above_bottom D hz]
  have h₂ : 1 ≤ 3+2*P.Z z.2 := by linarith
  have h₃ : 3+2*P.Z z.2 ≤ 2 := by linarith
  have hs : 0 < P.h/256 := by linarith [P.hpos]
  have ho : fderiv ℝ (P.lowerTest t) z (0,z.2) < 0 := by
    rw [(P.lower_along _ _ _).first]
    simp only [mul_zero,sub_zero]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hs
      (mul_neg_of_pos_of_neg (by linarith) (by linarith))).trans_le hy)
  obtain ⟨v,hv',hE,hQ⟩ := D.test z hz ht (P.lowerTest t) (P.lower_along t z 0).reg hm (fun _ ↦ ho)
  rw [(P.lower_along _ _ _).first] at hE
  rw [(P.lower_along _ _ _).second] at hQ
  simp only [mul_one,one_pow] at hE hQ
  have h₄ : |(3+2*P.Z z.2)*P.Z v - (z.1-t)/2| ≤ 4 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 3+2*P.Z z.2),abs_div,abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    have h₅ := mul_le_mul h₃ ((P.Zle v).trans_eq hv') (abs_nonneg _) (by norm_num)
    linarith
  have h₆ : |P.Y v| ≤ 1/4 := by
    rw [← sub_eq_zero.mp hE,abs_mul,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left h₄ hs.le,P.hle]
  have h₇ := P.pyth v
  rw [hv'] at h₇
  have h₈ := nonpos_of_mul_nonpos_right hQ hs
  nlinarith [(abs_le.mp h₆).1,(abs_le.mp h₆).2]

theorem Frame.lower_bound (D : Contact W b F) (L : Long P b d)
    (hz : z ∈ F) (ht : |z.1| ≤ d) (hv : P.Z z.2 ≤ -1/2) (hy : 0 < P.Y z.2) :
    P.h/256 ≤ P.Y z.2 := by
  let K := {w : ℝ × Vec 2 | |w.1-z.1| ≤ 4 ∧ P.Z w.2 ≤ -1/2 ∧ 0 ≤ P.Y w.2}
  have hc : IsClosed K := (isClosed_le
    (show Continuous (fun w : ℝ × Vec 2 ↦ |w.1-z.1|) by fun_prop)
    (continuous_const (y := (4:ℝ)))).inter
    ((isClosed_le (P.Z.continuous.comp continuous_snd) (continuous_const (y := -1/2))).inter
      (isClosed_le (continuous_const (y := 0)) (P.Y.continuous.comp continuous_snd)))
  have ha : Continuous (P.lowerTest z.1) := continuous_iff_continuousAt.mpr fun w ↦
    (P.lower_along z.1 w 0).reg.continuousAt
  have hm : z ∈ F ∩ K := ⟨hz,by simp,hv,hy.le⟩
  obtain ⟨w,hw,hmax⟩ := (D.compact.inter_right hc).exists_isMaxOn ⟨z,hm⟩ ha.continuousOn
  by_contra! hn
  have hp : 0 < P.lowerTest z.1 w := by
    apply lt_of_lt_of_le _ (hmax hm)
    rw [lowerTest,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    have hh := P.above_bottom D hz
    have he : 1 ≤ 1+(1+P.Z z.2)+(1+P.Z z.2)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left he (by linarith [P.hpos] : 0 ≤ P.h/256)]
  obtain ⟨hu,hv',hy'⟩ := hw.2
  have htd : |w.1| ≤ d+4 := by
    have h := abs_add_le (w.1-z.1) z.1
    rw [sub_add_cancel] at h
    linarith
  have hshift := P.shift_tiny L.dpos.le htd
  have hcut : P.Z w.2 ≤ -P.shift d w.1 := by linarith
  have hY := lt_of_le_of_ne hy' (Ne.symm (P.off_cut D L hw.1 htd hcut))
  have he : 1+(1+P.Z w.2)+(1+P.Z w.2)^2 ≤ 2 := by
    nlinarith [P.above_bottom D hw.1]
  have he' : 0 < P.h/256 := by linarith [P.hpos]
  have hv₀ : P.Z w.2 < -1/2 := by
    by_contra! h
    have hh := (P.below D L hw.1 htd hcut).2 h hY
    unfold lowerTest at hp
    linarith [mul_le_mul_of_nonneg_left he he'.le,
      mul_le_mul_of_nonneg_left hv' P.hpos.le,mul_nonneg he'.le (sq_nonneg (w.1-z.1))]
  have hu₀ : |w.1-z.1| < 4 := by
    by_contra! h
    have h₀ : (w.1-z.1)^2 = 16 := by rw [← sq_abs,hu.antisymm h]; norm_num
    unfold lowerTest at hp
    rw [h₀] at hp
    linarith [mul_le_mul_of_nonneg_left he he'.le]
  have hK : K ∈ 𝓝 w := by
    filter_upwards [((continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const hu₀), (P.Z.continuous.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const hv₀, continuousAt_const.eventually_lt
          (P.Y.continuous.comp continuous_snd).continuousAt hY] with y h₁ h₂ h₃
    exact ⟨h₁.le,h₂.le,h₃.le⟩
  apply P.lower_excludes D hw.1 (abs_lt.mp (by linarith [L.time])) hu hy' hv'
  have hl := hmax.isLocalMaxOn
  unfold IsLocalMaxOn at *
  rwa [inter_comm,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hK)] at hl


end DiskUpper

end RobustWave
