module

public import Solution.TruncatedSets

/-! The two-set second derivative test of Appendix A. Nearby genuine quadratic tests suffice. An arbitrary positive error in the upper matrix bound is allowed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set F} {z : E × F} {D : Bi (E × F)} {δ : ℝ}

theorem sum_test [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hs : IsClosed S) (ht : IsClosed T) (hz : z ∈ S ×ˢ T) {Φ : E × F → ℝ}
    (hf : ContDiffAt ℝ 2 Φ z) (hm : IsLocalMinOn Φ (S ×ˢ T) z)
    (hc : ∀ v, ‖v‖^2 ≤ D v v) (hsd : Separate D) (hd : 0 < δ) {η : ℝ} (he : 0 < η) :
    ∃ w ∈ S ×ˢ T, ∃ q L, dist w z < η ∧ dist q (fderiv ℝ Φ z) < η ∧
      Lower (S ×ˢ T) w q L ∧ Separate L ∧
      ∀ v, L v v ≤ fderiv ℝ (fderiv ℝ Φ) z v v + δ*D v v := by
  have hd' : 0 < δ/8 := by positivity
  obtain ⟨s,hsa,h⟩ := local_model hs ht hz hf hm hc hd'
  let H := fderiv ℝ (fderiv ℝ Φ) z
  let M := (1/2 : ℝ) • H + (δ/8) • D
  let B := 1+‖sym (M + (2*(δ/8)) • D)‖
  have hb : 0 < B := by unfold B; positivity
  let r := min (min (η/4) (s/4)) (η/(2*B))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2*r < s := by
    linarith [show r ≤ s/4 from (min_le_left ..).trans (min_le_right ..)]
  obtain ⟨v,hv,q,L,hv',hq,hl,hs',hh⟩ := h.split (piece_compact hs _ _)
    (piece_compact ht _ _) hsd hr
  rw [prod_piece] at hv hl
  refine ⟨z+v,hv.2,q,L,?_,?_,lower_back (hv'.trans_lt hr') hl,hs',?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left]
    linarith [show r ≤ η/4 from (min_le_left ..).trans (min_le_left ..)]
  · rw [dist_eq_norm]
    apply hq.trans_lt
    change B*r < η
    have hh := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (show r ≤ η/(2*B) from min_le_right ..)
    linarith
  intro a
  have hu := hh a
  simp only [add_apply,smul_apply,smul_eq_mul] at hu
  linarith

theorem sum_test_eventually [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hs : IsClosed S) (ht : IsClosed T) (hz : z ∈ S ×ˢ T) {Φ : E × F → ℝ}
    (hf : ContDiffAt ℝ 2 Φ z) (hm : IsLocalMinOn Φ (S ×ˢ T) z)
    (hc : ∀ v, ‖v‖^2 ≤ D v v) (hsd : Separate D)
    {P : (E × F) × ((E × F) →L[ℝ] ℝ) × ℝ → Prop}
    (hp : ∀ᶠ a in 𝓝 (z,fderiv ℝ Φ z,(0:ℝ)), P a) :
    ∃ w ∈ S ×ˢ T, ∃ q L ε, P (w,q,ε) ∧ Lower (S ×ˢ T) w q L ∧ Separate L ∧
      ∀ v, L v v ≤ fderiv ℝ (fderiv ℝ Φ) z v v + ε*D v v := by
  obtain ⟨η,he,hh⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨w,hw,q,L,h₁,h₂,h₃,h₄,h₅⟩ := sum_test hs ht hz hf hm hc hsd (half_pos he) he
  refine ⟨w,hw,q,L,η/2,hh ?_,h₃,h₄,h₅⟩
  simp only [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,
    abs_of_pos (half_pos he)]
  rw [Prod.dist_eq,max_lt_iff] at h₁
  exact ⟨h₁,h₂,by linarith⟩

end Sums

end RobustWave
