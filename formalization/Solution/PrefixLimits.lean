module

public import Solution.Evolution

/-! Continuity of prefix integrals in the uniform norm and the Bochner L² norm. The lower endpoint is included. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b t : ℝ} {f g : ℝ → E} {F : ℕ → ℝ → E}

theorem past_congr (ht : t ∈ J b) (h : f =ᵐ[timeVol b] g) :
    past b f t = past b g t :=
  integral_congr_ae (h.filter_mono (ae_mono (prefix_measure_le ht)))

theorem past_eqOn (ht : t ∈ J b) (h : EqOn f g (J b)) :
    past b f t = past b g t :=
  past_congr ht ((ae_restrict_mem measurableSet_Icc).mono h)

theorem past_tendsto (ht : t ∈ J b) (hc : ∀ j, ContinuousOn (F j) (J b))
    (hf : ContinuousOn f (J b)) (h : TendstoUniformlyOn F f atTop (J b)) :
    Tendsto (fun j ↦ past b (F j) t) atTop (𝓝 (past b f t)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc (a := -b) (b := b) |>.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Icc (-b) t)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ ↦ K+1)
    (.of_forall fun j ↦ (prefix_integrable ht (hc j)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hr' : r ∈ J b := ⟨hr.1,hr.2.trans ht.2⟩
    rw [add_comm]
    rw [← dist_zero_right (F j r)]
    exact (dist_triangle _ (f r) _).trans (add_le_add
      ((dist_comm _ _).trans_le (hj _ hr').le) ((dist_zero_right _).trans_le (hK _ hr')))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact h.tendsto_at ⟨hr.1,hr.2.trans ht.2⟩

theorem past_l2 (ht : t ∈ J b) (hf : MemLp f 2 (timeVol b)) :
    ‖past b f t‖ ≤ l2 (timeVol b) (fun _ ↦ (1:ℝ)) * l2 (timeVol b) f := by
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine (norm_integral_le_integral_norm f).trans ((integral_mono_measure
    (prefix_measure_le ht) (.of_forall fun _ ↦ norm_nonneg _) (hf.integrable (by norm_num)).norm).trans ?_)
  have hi := abs_integral_mul_le_l2 (memLp_time (continuous_const (y := (1:ℝ))) b) hf.norm
  simp only [one_mul,l2_norm hf] at hi
  exact (le_abs_self _).trans hi

theorem pastLp_cont (ht : t ∈ J b) :
    Continuous (fun F : TimeL2 b E ↦ past b F t) := by
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine LipschitzWith.continuous (K := ⟨l2 (timeVol b) (fun _ ↦ (1:ℝ)),l2_nonneg _ _⟩)
    (lipschitzWith_iff_dist_le_mul.mpr fun F G ↦ ?_)
  rw [dist_eq_norm,dist_eq_norm,← past_sub ht ((Lp.memLp F).integrable (by norm_num))
    ((Lp.memLp G).integrable (by norm_num)),← past_congr ht (Lp.coeFn_sub _ _)]
  have hl := past_l2 ht (Lp.memLp (F-G))
  rw [l2_norm_of_rep (p := F-G) (Filter.EventuallyEq.refl _ _)] at hl
  exact hl

end RobustWave
