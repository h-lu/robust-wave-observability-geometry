module

public import Solution.ConeZero
public import Solution.PositiveTimes

/-! The uniform finite-bound estimate at the circumradius, including the distinction between equality and strict diameter and the strictly shorter time for each fixed bound. -/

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

theorem relative_all (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hb : 0 < b) (hp : K ⊆ closedBall p b) (hf : Free (flat Ω) b (Ω \ K) n) :
    AllBalls (flat Ω) b (J b ×ˢ ((flat Ω).D \ K)) n := by
  obtain ⟨C,hC,h⟩ := hf
  have hf' : Free (flat Ω) b ((flat Ω).D \ K) n :=
    ⟨C,hC,h.mono_window hC.le (prod_mono Subset.rfl (sdiff_subset_sdiff_left subset_closure))⟩
  intro M hM
  by_contra hn
  obtain ⟨E⟩ := limit_of_failure hΩ.admissible hb hM hf' hn
  exact Limit.vertex_impossible (hΩ := hΩ) hK hk hp E

theorem robust (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hi : K.Nonempty) (hb : 0 < b)
    (hl : diam K < fullTime b) (hr : fullTime (radius K) ≤ fullTime b) (n : ℕ) :
    AllBalls (flat Ω) b (J b ×ˢ (Ω \ K)) n := by
  have hf := Aperture.free_of_diam_lt hΩ hK hk hi hb hl n
  obtain ⟨p,hp⟩ := radius_attained hK.isBounded hi
  have he : radius K ≤ b := by unfold fullTime at hr; linarith
  have h := relative_all hΩ hK hk hb (hp.trans (closedBall_subset_closedBall he)) hf
  exact (flat_interior_window hΩ.2.1 h).mono_window
    (prod_mono Subset.rfl fun _ hx ↦ ⟨hx.1,hx.2.2⟩)

theorem necessary_diam (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hb : 0 < b) (hn : 0 < n)
    (h : AllBalls (flat Ω) b (J b ×ˢ (Ω \ K)) n) : diam K < fullTime b := by
  have := hΩ.volumeFacts.finite
  exact (Aperture.free_iff hΩ hK hk hc hi hb hn).mp (free_iff_zero_ball.mpr (h 0 le_rfl))

theorem shorter_each (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hi : K.Nonempty) (hb : 0 < b) (hl : diam K < fullTime (radius K))
    (h : fullTime b = fullTime (radius K)) (n : ℕ) (hM : 0 ≤ M) :
    ∃ a ∈ Ioo 0 b, OneBall (flat Ω) a (J a ×ˢ (Ω \ K)) n M :=
  ((robust hΩ hK hk hi hb (hl.trans_eq h.symm) h.ge n) M hM).shorten hΩ.admissible
    (fun _ hx ↦ subset_closure hx.1) hb hM

end Endpoint

end RobustWave
