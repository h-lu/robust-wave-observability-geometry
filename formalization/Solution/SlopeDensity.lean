module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Solution.Statement
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A positive measure set of upper contacts has a point at which its slopes are differentiable and every infinitesimal direction can be sampled. -/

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


open scoped Pointwise NNReal
open MeasureTheory.Measure

def FullDirections (S : Set E) (x : E) : Prop :=
  ∀ v : E, ∃ a : ℝ → E, Tendsto a (𝓝[>] 0) (𝓝 v) ∧ ∀ t > 0, x + t • a t ∈ S

variable [FiniteDimensional ℝ E]

theorem full_of_density [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hs : IsCompact S) (hx : x ∈ S)
    (hd : Tendsto (fun r ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)) :
    FullDirections S x := by
  intro v
  choose y hy hm using fun t : ℝ ↦ hs.exists_isMinOn ⟨x,hx⟩
    (show Continuous (fun y ↦ dist (t⁻¹ • (y-x)) v) by fun_prop).continuousOn
  refine ⟨fun t ↦ t⁻¹ • (y t-x),Metric.tendsto_nhds.mpr ?_,fun t ht ↦ ?_⟩
  · intro ε he
    have he' := half_pos he
    have h := eventually_nonempty_inter_smul_of_density_one μ S x hd _
      measurableSet_closedBall (measure_closedBall_pos μ v he').ne'
    filter_upwards [h,self_mem_nhdsWithin] with t h ht
    obtain ⟨z,hz,hz'⟩ := h
    obtain ⟨a,ha,rfl⟩ : ∃ a, a ∈ closedBall v (ε/2) ∧ z = x + t • a := by
      obtain ⟨b,hb,c,hc,rfl⟩ := Set.mem_add.mp hz'
      obtain ⟨a,ha,rfl⟩ := Set.mem_smul_set.mp hc
      exact ⟨a,ha,by rw [Set.mem_singleton_iff.mp hb]⟩
    apply (hm t hz).trans_lt
    dsimp only
    rw [add_sub_cancel_left,inv_smul_smul₀ (show t ≠ 0 from ne_of_gt ht)]
    exact (mem_closedBall.mp ha).trans_lt (by linarith)
  · rw [smul_inv_smul₀ ht.ne',add_sub_cancel]
    exact hy t

theorem dual_rank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  rw [LinearMap.toContinuousLinearMap.symm.finrank_eq,
    Module.finrank_linearMap ℝ ℝ,finrank_self,mul_one]

theorem slope_density (hs : IsCompact S) {K : ℝ≥0} (hg : LipschitzOnWith K g S)
    (h : (g '' S) ∈ 𝓝 0) :
    ∃ x ∈ S, FullDirections S x ∧ DifferentiableWithinAt ℝ g S x := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := hausdorffMeasure (X:=E) (finrank ℝ E : ℝ)
  let ν := hausdorffMeasure (X:=E →L[ℝ] ℝ) (finrank ℝ (E →L[ℝ] ℝ) : ℝ)
  have hμ : μ S ≠ 0 := by
    intro hz
    have hp : 0 < ν (g '' S) := measure_pos_of_mem_nhds _ h
    dsimp only [ν] at hp
    rw [dual_rank] at hp
    have hle := hg.hausdorffMeasure_image_le (d:=(finrank ℝ E : ℝ)) (by positivity)
    change _ ≤ _ * μ S at hle
    rw [hz,mul_zero] at hle
    exact hp.not_ge hle
  have : NeZero (μ.restrict S) := ⟨mt restrict_eq_zero.mp hμ⟩
  have hm := hs.isClosed.measurableSet
  obtain ⟨x,hx,hd,hg'⟩ := ((ae_restrict_mem (μ:=μ) hm).and
    ((Besicovitch.ae_tendsto_measure_inter_div μ S).and (hg.ae_differentiableWithinAt hm))).exists
  exact ⟨x,hx,full_of_density μ hs hx hd,hg'⟩

end Sums

end RobustWave
