module

public import Solution.ConeVolume

/-! Propagation on compact subsets outside the cone bounds the middle pairings. A continuous scalar pairing upgrades almost-everywhere bounds to the time faces. -/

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
namespace Limit
variable (E₀ : Limit hΩ.admissible b M ((flat Ω).D \ K) n)

theorem outside_ae (hK : IsCompact K) (hk : K ⊆ Ω) (hp : K ⊆ closedBall p b)
    (hr : 0 < r) (hb : r ≤ b) :
    ∀ᵐ t ∂volume.restrict (Icc 0 r), (fun x ↦ E₀.rep (t,x)) =ᵐ[
      (flat Ω).vol.restrict ((flat Ω).D \ ball p (2*r))] 0 := by
  let W := Icc 0 r ×ˢ ((flat Ω).D \ ball p (2*r))
  have hc : IsCompact W := isCompact_Icc.prod (hΩ.admissible.2.1.diff isOpen_ball)
  have h : W ⊆ (domain hΩ.admissible b ((flat Ω).D \ K)).reached := by
    intro z hz
    by_contra hn
    have he := dark_cone hΩ hK hk (hr.trans_le hb) hp (z := z) hn
    rw [abs_of_nonneg hz.1.1] at he
    exact hz.2.2 (mem_ball.mpr (by linarith [hz.1.2]))
  have hv := E₀.zero_compact hc h
  unfold W at hv
  have := hΩ.volumeFacts.finite
  rw [slab,← Measure.prod_restrict,Measure.restrict_restrict_of_subset (middle_span hr.le hb)] at hv
  exact Measure.ae_ae_of_ae_prod hv

theorem cone_test (hK : IsCompact K) (hk : K ⊆ Ω) (hp : K ⊆ closedBall p b)
    (g : Core hΩ.admissible n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → r ≤ b → 2*r ≤ 1 → ∀ t ∈ Icc 0 r,
      |⟪E₀.pos t,valL hΩ.admissible n g⟫| ≤ ‖E₀.pos t‖ * (D*r) := by
  obtain ⟨D,hD,hd⟩ := test_size hΩ g.test.1.continuous
  refine ⟨D,hD,fun r hr hb hs ↦ ?_⟩
  let f (t : ℝ) := |⟪E₀.pos t,valL hΩ.admissible n g⟫|
  let c (t : ℝ) := ‖E₀.pos t‖ * (D*r)
  have hsub := middle_span hr.le hb
  have hf : ContinuousOn f (Icc 0 r) :=
    ((E₀.cont.mono hsub).inner (𝕜 := ℝ) continuousOn_const).abs
  have hc : ContinuousOn c (Icc 0 r) := (E₀.cont.mono hsub).norm.mul continuousOn_const
  have he : f =ᵐ[volume.restrict (Icc 0 r)] (fun t ↦ min (f t) (c t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,E₀.outside_ae (hΩ := hΩ) hK hk hp hr hb] with t ht hz
    have hu := E₀.repr t (hsub ht)
    refine (min_eq_left ?_).symm
    have ha := local_pair hΩ g (E₀.path.slice (hsub ht)) hz
    rw [pair_L2 hu g.valL_ae.symm,l2_norm_of_rep hu] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (hd p r hr hs) (norm_nonneg _))
  intro t ht
  exact (Measure.eqOn_Icc_of_ae_eq volume hr.ne he hf (hf.inf hc) ht).trans_le (min_le_right _ _)

end Limit

end Endpoint

end RobustWave
