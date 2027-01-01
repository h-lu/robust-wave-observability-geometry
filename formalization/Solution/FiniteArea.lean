module

public import Solution.FlatArea
public import Solution.FlatWall
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite wall area and admissibility for each frozen smooth bounded Euclidean domain. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric
variable {d : ℕ} {Ω : Set (Vec d)}

/-- Near a regular level the implicit function is Lipschitz on a closed ball
in the kernel. Its image contains the level set in a neighborhood. -/
theorem regular_level_finite {F : Set (Vec d)} {x : Vec d} {ρ : Vec d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hd : fderiv ℝ ρ x ≠ 0)
    (he : ∀ᶠ y in 𝓝[F] x, ρ y = ρ x) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)).FiniteAtFilter (𝓝[F] x) := by
  let L := fderiv ℝ ρ x
  have hn : L.toLinearMap ≠ 0 := fun h ↦ hd (ContinuousLinearMap.ext
    fun v ↦ DFunLike.congr_fun h v)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace_fin] at hdim
  have hdim' : d-1 = Module.finrank ℝ L.ker := by omega
  have hs := Module.Dual.range_eq_top_of_ne_zero hn
  have h : HasStrictFDerivAt ρ L x := hρ.hasStrictFDerivAt (by simp)
  let Φ := h.implicitToOpenPartialHomeomorph ρ L hs
  let ψ := h.implicitFunction ρ L hs (ρ x)
  have ht : Tendsto (fun y ↦ (Φ y).2) (𝓝 x) (𝓝 (0 : L.ker)) := by
    have hct := (Φ.continuousAt (h.mem_implicitToOpenPartialHomeomorph_source hs)).snd
    have he' : Φ x = (ρ x,0) := h.implicitToOpenPartialHomeomorph_self hs
    simpa only [he'] using hct.tendsto
  obtain ⟨K,U,hU,hK⟩ := (h.to_implicitFunction hs).exists_lipschitzOnWith
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let A := closedBall (0 : L.ker) (r/2)
  have hA : A ∈ 𝓝 (0 : L.ker) := closedBall_mem_nhds _ (by positivity)
  have hsub : A ⊆ U := (closedBall_subset_ball (by linarith : r/2 < r)).trans hball
  refine ⟨ψ '' A,?_,?_⟩
  · filter_upwards [he, (ht.eventually hA).filter_mono nhdsWithin_le_nhds,
      (h.eq_implicitFunction hs).filter_mono nhdsWithin_le_nhds] with y hy hyA heq
    refine ⟨(Φ y).2,hyA,?_⟩
    rw [hy] at heq
    exact heq
  · have hL : LipschitzOnWith K ψ A := hK.mono hsub
    rw [hdim']
    apply (hL.hausdorffMeasure_image_le (by positivity)).trans_lt
    rw [ENNReal.rpow_natCast]
    have hfinite : Measure.hausdorffMeasure (Module.finrank ℝ L.ker : ℝ) A < ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) hfinite

theorem SmoothDomain.finite_wall (h : SmoothDomain Ω) :
    Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) (frontier Ω) < ⊤ := by
  have hc := h.2.2.1.isCompact_closure.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure (s := Ω))
  apply hc.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨ρ,hρ,h0,hd,he⟩ := h.2.2.2.2 x hx
  apply regular_level_finite hρ hd
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
    (closed_sublevel_near hρ hd he).filter_mono nhdsWithin_le_nhds] with y hy hy' hyc
  rw [h0]
  exact le_antisymm (hyc.mp hy.1) (not_lt.mp fun hlt ↦
    hy.2 (h.2.1.interior_eq.symm ▸ hy'.mpr hlt))

theorem SmoothDomain.finite_area (h : SmoothDomain Ω) :
    Measure.euclideanHausdorffMeasure (d-1) (frontier Ω) ≠ ⊤ := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure,smul_apply,smul_eq_mul]
  exact (ENNReal.mul_lt_top
    (ENNReal.div_lt_top (measure_ball_lt_top.ne) (by positivity)) h.finite_wall).ne

theorem SmoothDomain.admissible (h : SmoothDomain Ω) : Admissible (flat Ω) := by
  refine ⟨h.1,h.volumeFacts.compact,h.2.2.2.1.closure,?_,?_,
    fun _ hx ↦ h.wall hx,?_,?_⟩
  · exact congrArg closure h.interior_closure
  · intro x i j
    simp only [flat_metric]
    exact contDiffOn_const
  · change Induced (flat Ω) d (interior (closure Ω)) _
    rw [h.interior_closure]
    exact flat_volume_induced h.2.1 h.2.2.1
  · change Induced (flat Ω) (d-1) (frontier (closure Ω)) _
    rw [h.frontier_closure]
    exact flat_area_induced h.finite_area

end RobustWave
