module

public import Solution.OpenEllipse

/-! An open time range for close comparison, with strict input clearance and short time displacement. -/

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

namespace Axes
variable {P : Axes}


theorem Valid.Hpos (h : P.Valid C s) : 0 < P.H s := h.positive.trans h.narrow
theorem Valid.Epos (h : P.Valid C s) : 0 < P.E s :=
  sq_pos_of_pos (div_pos h.positive h.Hpos)
theorem Valid.Elt (h : P.Valid C s) : P.E s < 1 := by
  have hu := (div_lt_one h.Hpos).mpr h.narrow
  unfold E
  nlinarith [div_pos h.positive h.Hpos]

structure NearAt (P : Axes) (C b η s : ℝ) : Prop extends P.Valid C s where
  inside : |P.f s|+2*(P.H s-P.w s) < b
  short : P.H s + |P.f s-s| < η

variable {η : ℝ}

theorem near_open (h : (near b K r A e).NearAt C b η s) :
    ∀ᶠ t in 𝓝 s, (near b K r A e).NearAt C b η t := by
  let P := near b K r A e
  have hw : Continuous P.w := by unfold P near; dsimp; fun_prop
  have hh : Continuous P.H := by unfold P near; dsimp; fun_prop
  have hf : Continuous P.f := by unfold P near; dsimp; fun_prop
  have hc : Continuous P.c := by unfold P near; dsimp; fun_prop
  have hg : Continuous P.g := by unfold P near; dsimp; fun_prop
  have hD : Continuous P.D := by unfold P near; dsimp; fun_prop
  have hG : Continuous P.G := by unfold P near; dsimp; fun_prop
  have hB : Continuous P.B := (hh.mul (closeL_cont _)).sub hg
  have hE : ContinuousAt P.E s := (hw.continuousAt.div hh.continuousAt h.Hpos.ne').pow _
  have ht : ∀ᶠ t in 𝓝 s, P.strong C t := by
    unfold strong
    apply uniform isCompact_Icc
    intro μ hm a x hx _ ha
    have hi : Tendsto id μ (𝓝 s) := tendsto_id.mono_left hm
    exact (h.tests x hx).stable h.Epos hx (hh.continuousAt.tendsto.comp hi)
      (hE.tendsto.comp hi) ha (hB.continuousAt.tendsto.comp hi) (hc.continuousAt.tendsto.comp hi)
      (hg.continuousAt.tendsto.comp hi) (hD.continuousAt.tendsto.comp hi) (hG.continuousAt.tendsto.comp hi)
  have h₁ : Continuous (fun t ↦ |P.f t|+2*(P.H t-P.w t)) := by fun_prop
  have h₂ : Continuous (fun t ↦ P.H t+|P.f t-t|) := by fun_prop
  filter_upwards [ht,hw.continuousAt.eventually (lt_mem_nhds h.positive),
    hw.continuousAt.eventually_lt hh.continuousAt h.narrow,
    h₁.continuousAt.eventually (gt_mem_nhds h.inside),
    h₂.continuousAt.eventually (gt_mem_nhds h.short)] with t ht' hp hn h₁' h₂'
  exact ⟨⟨hp,hn,ht'⟩,h₁',h₂'⟩

theorem extend_J {R : ℝ → Prop} (hb : 0 ≤ b) (hr : ∀ s ∈ J b, ∀ᶠ t in 𝓝 s, R t) :
    ∃ a > b, ∀ t ∈ J a, R t := by
  have hh := neg_le_self hb
  obtain ⟨l,u,_,hl,hl'⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hr _ (left_mem_Icc.mpr hh))
  obtain ⟨v,w,_,hw,hw'⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hr _ (right_mem_Icc.mpr hh))
  obtain ⟨h₁,h₂⟩ := Icc_mem_nhds_iff.mp hl
  obtain ⟨h₃,h₄⟩ := Icc_mem_nhds_iff.mp hw
  refine ⟨min (-l) w,lt_min (by linarith) h₄,?_⟩
  intro t ht
  rcases le_total t (-b) with h|h
  · apply hl'
    exact ⟨by linarith [ht.1,min_le_left (-l) w],h.trans (by linarith)⟩
  rcases le_total t b with h'|h'
  · exact (hr t ⟨h,h'⟩).self_of_nhds
  apply hw'
  exact ⟨by linarith,ht.2.trans (min_le_right _ _)⟩

end Axes

end Profile

end RobustWave
