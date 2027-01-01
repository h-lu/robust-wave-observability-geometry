module

public import Solution.SlopeSupport

/-! A tilted maximum close to a strict quadratic maximum with a second order expansion there. -/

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


variable [FiniteDimensional ℝ E] {a : ℝ}

def faces (f : E → ℝ) (r : ℝ) : Set E :=
  {x ∈ closedBall 0 r | ∃ p ∈ closedBall 0 r, Above f x p}

theorem faces_compact (hf : Continuous f) (r : ℝ) : IsCompact (faces f r) := by
  let T := {z : E × (E →L[ℝ] ℝ) | Above f z.1 z.2}
  have ht : IsClosed T := by
    unfold T Above
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y ↦ isClosed_le (by fun_prop) continuous_const
  have he : faces f r =
      Prod.fst '' ((closedBall 0 r ×ˢ closedBall 0 r) ∩ T) := by
    ext x
    constructor
    · rintro ⟨hx,p,hp,hh⟩
      exact ⟨(x,p),⟨⟨hx,hp⟩,hh⟩,rfl⟩
    rintro ⟨⟨y,q⟩,⟨⟨hy,hq⟩,hh⟩,rfl⟩
    exact ⟨hy,q,hq,hh⟩
  rw [he]
  exact (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right ht).image
    continuous_fst

theorem slope_range (hf : Continuous f) (hr : 0 < r) (ha : 0 < a)
    (ho : f 0 = 0) (hu : ∀ x, f x ≤ -a*‖x‖^2) :
    ∀ᶠ p : E →L[ℝ] ℝ in 𝓝 0, ∃ x ∈ faces f r, Above f x p := by
  filter_upwards [closedBall_mem_nhds (0 : E →L[ℝ] ℝ) hr,
    closedBall_mem_nhds 0 (mul_pos ha hr)] with p hp hp'
  rw [mem_closedBall,dist_zero_right] at hp'
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) r).exists_isMaxOn ⟨0,mem_closedBall_self hr.le⟩
    (hf.sub p.continuous).continuousOn
  have hh : Above f x p := by
    intro y
    rw [map_sub]
    have h : f y - p y ≤ f x - p x := by
      by_cases hy : y ∈ closedBall (0:E) r
      · exact hm hy
      have hz := hm (mem_closedBall_self hr.le)
      simp [ho] at hz
      rw [mem_closedBall,dist_zero_right,not_le] at hy
      have hpy := p.le_opNorm y
      rw [Real.norm_eq_abs] at hpy
      have hle := hpy.trans (mul_le_mul_of_nonneg_right
        (hp'.trans (mul_le_mul_of_nonneg_left hy.le ha.le)) (norm_nonneg _))
      linarith [hu y,neg_le_abs (p y)]
    linarith
  exact ⟨x,⟨hx,p,hp,hh⟩,hh⟩

theorem near_max (hf : Continuous f) (hr : 0 < r) (ha : 0 < a)
    (ho : f 0 = 0) (hu : ∀ x, f x ≤ -a*‖x‖^2)
    (hc : 0 ≤ C) (hl : ∀ x, ∃ p : E →L[ℝ] ℝ, ∀ y, -C*‖y-x‖^2 ≤ f y - f x - p (y-x)) :
    ∃ x p L, ‖x‖ ≤ r ∧ ‖p‖ ≤ r ∧ Above f x p ∧ Expansion f p x L ∧ ∀ v, L v v ≤ 0 := by
  choose g hg using hl
  have hs (x) (hx : x ∈ faces f r) :
      ‖g x‖ ≤ r ∧ Above f x (g x) := by
    obtain ⟨_,q,hq,hh⟩ := hx
    rw [hh.unique (hg x)]
    exact ⟨by simpa using hq,hh⟩
  have hh : Touched f g (faces f r) C := by
    intro x hx y
    rw [abs_le,←neg_mul]
    exact ⟨hg x y,((hs x hx).2 y).trans (by positivity)⟩
  have hn : g '' faces f r ∈ 𝓝 0 := by
    filter_upwards [slope_range hf hr ha ho hu] with p h
    obtain ⟨x,hx,hp⟩ := h
    exact ⟨x,hx,hp.unique (hg x)⟩
  obtain ⟨x,hx,hd,L,hL⟩ := slope_density (faces_compact hf _) (hh.lipschitz hc) hn
  have h := hh.expansion hx hd hL
  exact ⟨x,g x,L,by simpa using hx.1,(hs _ hx).1,(hs _ hx).2,h,h.nonpos (hs _ hx).2⟩

end Sums

end RobustWave
