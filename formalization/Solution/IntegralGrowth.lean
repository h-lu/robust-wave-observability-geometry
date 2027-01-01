module

public import Solution.IntegralPath
public import TauCeti.Analysis.ODE.Gronwall

/-! Two-sided integral Grönwall on the actual closed time window. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

theorem integral_growth {b K s t : ℝ} {E : ℝ → ℝ} (hE : ContinuousOn E (J b)) (hK : 0 ≤ K)
    (h : ∀ r ∈ J b, ∀ u ∈ J b, r ≤ u →
      |E u - E r| ≤ K * ∫ a in r..u, E a)
    (hs : s ∈ J b) (ht : t ∈ J b) : E t ≤ E s * Real.exp (K * |t - s|) := by
  rcases le_total s t with hst|hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    have hi : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
    refine TauCeti.le_mul_exp_of_le_add_mul_integral (hE.mono hi) hK ?_ t ⟨hst,le_rfl⟩
    intro u hu
    rw [add_comm,← sub_le_iff_le_add]
    exact (le_abs_self _).trans (h _ hs _ (hi hu) hu.1)
  have hi (u) (hu : u ∈ Icc (-s) (-t)) : -u ∈ J b :=
    ⟨by linarith [ht.1,hu.2],by linarith [hs.2,hu.1]⟩
  have hc : ContinuousOn (fun u ↦ E (-u)) (Icc (-s) (-t)) :=
    hE.comp continuous_neg.continuousOn hi
  rw [abs_of_nonpos (sub_nonpos.mpr hts),show -(t-s) = -t - -s by ring]
  suffices hv : E (-(-t)) ≤ E s * Real.exp (K * (-t - -s)) by simpa only [neg_neg] using hv
  refine TauCeti.le_mul_exp_of_le_add_mul_integral hc hK ?_ (-t) ⟨neg_le_neg hts,le_rfl⟩
  intro u hu
  rw [intervalIntegral.integral_comp_neg,neg_neg,add_comm,← sub_le_iff_le_add]
  refine (le_abs_self _).trans ?_
  rw [abs_sub_comm]
  exact h _ (hi u hu) _ hs (by linarith [hu.1])

end RobustWave
