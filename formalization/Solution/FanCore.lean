module

public import Solution.PacketRates

/-! A smaller kernel region inside the flat front. The depth is chosen after the finitely many ray directions. -/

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

variable {K O : Set (Vec d)} {a b c q r : ℝ} {v x : Vec d}

structure Deep {K : Set (Vec d)} {b : ℝ} (P : Fan K b) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ P.a/16
  thin : P.c * r^2 ≤ P.a/16
  spread : 300*P.q < P.c*r

theorem deep_exists (hK : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (hO : IsOpen O) (hk : K ⊆ O) (hb : 0 < b) (hr : b ≤ radius K) :
    ∃ (P : Fan K b) (r : ℝ), cthickening (5*P.a) K ⊆ O ∧ Deep P r := by
  obtain ⟨P,hP⟩ := Fan.exists_fan hK hne hc hO hk hb hr
  let H := 300*P.q+1
  have hp := P.pos
  have hh : 0 < H := by have := P.ratio; unfold H; positivity
  obtain ⟨c,hc,h₁,h₂⟩ := ((eventually_gt_atTop P.c).and
    ((eventually_gt_atTop (16*H/P.a)).and (eventually_gt_atTop (16*H^2/P.a)))).exists
  have hcp := P.depth.trans hc
  let P' : Fan K b := {P with c := c
                              depth := hcp
                              gain := P.gain.trans (by gcongr)
                              width := P.width.trans (by gcongr)}
  refine ⟨P',H/c,hP,?_,?_,?_,?_⟩
  · exact div_pos hh hcp
  · change H/c ≤ P.a/16
    rw [div_le_div_iff₀ hcp (by norm_num)]
    linarith [(div_lt_iff₀ hp).mp h₁]
  · change c*(H/c)^2 ≤ P.a/16
    rw [div_pow,← mul_div_assoc,pow_two c,mul_div_mul_left _ _ hcp.ne']
    rw [div_le_div_iff₀ hcp (by norm_num)]
    linarith [(div_lt_iff₀ hp).mp h₂]
  · change 300*P.q < c*(H/c)
    rw [mul_div_cancel₀ _ hcp.ne']
    unfold H; linarith

namespace Deep
variable {P : Fan K b} (h : Deep P r)
include h

theorem inner {x : Vec d} (hx : ‖x-P.p‖ ≤ r) : P.a < P.level x := by
  by_cases hp : x = P.p
  · rw [hp]; exact P.middle
  obtain ⟨v,hv,hs⟩ := P.spread _ (sub_ne_zero.mpr hp)
  have ht : 0 < ⟪v,x-P.p⟫ :=
    pos_of_mul_pos_right ((norm_nonneg _).trans_lt hs) P.ratio.le
  have hu := forward (a := P.a) P.depth ht.le
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) P.depth.le
  have hd := real_inner_le_norm v (x-P.p)
  rw [(P.valid v hv).1,one_mul] at hd
  exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith [P.pos,h.small,h.thin]) hu) (P.le_level _ hv)

theorem active {x : Vec d} (hx : r/100 ≤ ‖x-P.p‖) (he : P.level x = P.branch v x) :
    2 < P.c*⟪v,x-P.p⟫ := by
  have hn : x-P.p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by have := h.pos; positivity) hx)
  obtain ⟨u,hu,hs⟩ := P.spread _ hn
  have ht : 3 < P.c*⟪u,x-P.p⟫ := by
    apply lt_of_mul_lt_mul_left _ P.ratio.le
    linarith [h.spread,mul_lt_mul_of_pos_left hs P.depth,mul_le_mul_of_nonneg_left hx P.depth.le]
  have hc := P.depth
  have h₀ : 0 < ⟪u,x-P.p⟫ := pos_of_mul_pos_right (by linarith : 0 < P.c*⟪u,x-P.p⟫) hc.le
  have hm := P.le_level x hu
  rw [he,Fan.branch,Fan.branch,emerge (show 1 ≤ P.c*⟪u,x-P.p⟫ by linarith),raw] at hm
  have hs' : 1 < P.c*⟪v,x-P.p⟫ := by
    by_contra! hl
    have hh := (backwards (a := P.a) hc hl)
    unfold extra at hm
    nlinarith [(fall_bounds hc h₀.le).2,mul_lt_mul_of_pos_right ht h₀]
  rw [emerge hs'.le,raw] at hm
  by_contra! hl
  have h₁ : 0 < ⟪v,x-P.p⟫ := pos_of_mul_pos_right (by linarith : 0 < P.c*⟪v,x-P.p⟫) hc.le
  have hvu : ⟪v,x-P.p⟫ < ⟪u,x-P.p⟫ := lt_of_mul_lt_mul_left (by linarith) hc.le
  unfold extra at hm
  nlinarith only [hm,hvu,(fall_bounds hc h₀.le).2,(fall_bounds hc h₁.le).1,
    mul_lt_mul_of_pos_right ht h₀, mul_le_mul_of_nonneg_right hl h₁.le]

end Deep

end StarFront

end RobustWave
