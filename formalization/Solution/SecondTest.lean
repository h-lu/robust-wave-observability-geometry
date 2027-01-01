module

public import Solution.Light
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! First and second derivative tests used by the witness arguments in Sections 2, 12 and 13. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace RobustWave

section RealTest
variable {F : ℝ → ℝ} {a : ℝ}

theorem increases_right (h : HasDerivAt F a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 < F t := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,h.tendsto_slope_zero_right.eventually (lt_mem_nhds ha)] with t ht h'
  change 0 < t⁻¹ • (F (0+t) - F 0) at h'
  rw [smul_eq_mul, zero_add] at h'
  exact sub_pos.mp (pos_of_mul_pos_right h' (inv_pos.mpr ht).le)

/-- One-sided second order test. It needs no global convexity of the path. -/
theorem rises_right {G : ℝ → ℝ} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt F (G t) t)
    (h : HasDerivAt G a 0) (ha : 0 < a) (hg : 0 ≤ G 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 < F t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((increases_right h ha).and (hd.filter_mono nhdsWithin_le_nhds))
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨u,hu,?_⟩
  intro t ht
  have hd' (s : ℝ) (hss : s ∈ Icc 0 t) : HasDerivAt F (G s) s := by
    rcases hss.1.eq_or_lt with rfl | hlt
    · exact hd.self_of_nhds
    · exact (hs ⟨hlt,hss.2.trans ht.2⟩).2
  obtain ⟨s,hst,he⟩ := exists_hasDerivAt_eq_slope F G ht.1
    (fun s hss ↦ (hd' s hss).continuousAt.continuousWithinAt)
    (fun s hss ↦ hd' s (Ioo_subset_Icc_self hss))
  have hgs : 0 < G s := hg.trans_lt (hs ⟨hst.1,hst.2.le.trans ht.2⟩).1
  rw [he, sub_zero] at hgs
  have hh := (lt_div_iff₀ ht.1).mp hgs
  simpa using hh

/-- Strict improvement on the two sides of a nondegenerate critical point. -/
theorem strict_rises {F G : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (h : HasDerivAt G a 0) (ha : 0 < a) (hg : G 0 = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 < F t ∧ F 0 < F (-t) := by
  have h1 := rises_right (.of_forall hd) h ha hg.ge
  have hd' (s : ℝ) : HasDerivAt (fun t ↦ F (-t)) (-G (-s)) s := by
    simpa [Function.comp_def] using (hd (-s)).comp s (hasDerivAt_neg s)
  have h' : HasDerivAt (fun t ↦ -G (-t)) a 0 := by
    have h0 : HasDerivAt G a (-(0 : ℝ)) := by simpa
    simpa [Function.comp_def] using (h0.comp 0 (hasDerivAt_neg (0:ℝ))).fun_neg
  have h2 := rises_right (.of_forall hd') h' ha (by simp [hg])
  exact h1.and (by simpa using h2)

/-- Usable at a point of tangency on the moving front. -/
theorem rises_both {F G : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt F (G t) t)
    (h : HasDerivAt G a 0) (ha : 0 < a) (hg : G 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), F 0 ≤ F t := by
  have hh := strict_rises hd h ha hg
  have h1 := hh.mono fun _ ht ↦ ht.1
  have h2 := hh.mono fun _ ht ↦ ht.2
  obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h2
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hr) hs] with t ht
  rcases lt_trichotomy t 0 with hlt | rfl | hlt
  · have hlt' : -t ∈ Ioo (0:ℝ) r := ⟨neg_pos.mpr hlt,by linarith [ht.1]⟩
    have hz : F 0 < F (- -t) := hr' hlt'
    simpa using hz.le
  · exact le_rfl
  · exact (show F 0 < F t from hs' ⟨hlt,ht.2⟩).le

end RealTest

section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {c v : ℝ → E} {a : E}

/-- Second derivative of a scalar function on a parameterized curve.
The spatial acceleration term is needed at the reflecting wall. -/
theorem curve_deriv (hf : ContDiffAt ℝ 2 f (c 0))
    (hc : ∀ᶠ t in 𝓝 0, HasDerivAt c (v t) t) (hv : HasDerivAt v a 0) :
    HasDerivAt (deriv (f ∘ c))
      (fderiv ℝ (fun y ↦ fderiv ℝ f y (v 0)) (c 0) (v 0) + fderiv ℝ f (c 0) a) 0 := by
  have h0 := hc.self_of_nhds
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hd.clm_apply (hasFDerivAt_const (v 0) (c 0))).fderiv
  rw [he, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  refine ((hd.comp_hasDerivAt 0 h0).clm_apply hv).congr_of_eventuallyEq ?_
  have hs := (hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)
  filter_upwards [hc, h0.continuousAt.eventually hs] with t ht ht'
  exact (((ht'.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t ht).deriv

theorem curve_max_test (hm : IsLocalMax (f ∘ c) 0) (hf : ContDiffAt ℝ 2 f (c 0))
    (hc : ∀ᶠ t in 𝓝 0, HasDerivAt c (v t) t) (hv : HasDerivAt v a 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (v 0)) (c 0) (v 0) + fderiv ℝ f (c 0) a ≤ 0 := by
  have hs := (hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).eventually (by simp)
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt (f ∘ c) (deriv (f ∘ c) t) t := by
    filter_upwards [hc,hc.self_of_nhds.continuousAt.eventually hs] with t ht ht'
    exact ((ht'.differentiableAt one_ne_zero).comp t ht.differentiableAt).hasDerivAt
  by_contra! h
  have hi := rises_right hd (curve_deriv hf hc hv) h hm.deriv_eq_zero.ge
  obtain ⟨t,ht,ht'⟩ := (hi.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds hm)).exists
  exact ht.not_ge ht'
end Curve

end RobustWave
