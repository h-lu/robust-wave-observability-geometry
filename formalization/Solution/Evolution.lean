module

public import Solution.TraceExtension

/-! Evaluation at a time in the prescribed interval as a bounded linear function of the data. Continuity up to both endpoints follows by a uniform estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {F : ℝ → Lp (Vec n) 2 B.vol} {Z : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

namespace Traj
variable (f g : Traj hB n)


def eval (hB : Admissible B) (t : ℝ) (n : ℕ) : Traj hB n →ₗ[ℝ] H₀ hB n × Lp (Vec n) 2 B.vol :=
  ((embed hB n).toLinearMap.comp (atTime hB n t)).prod
    ((valL hB n).comp ((atTime hB n t).comp (diff hB n)))

def evolve (hB : Admissible B) (b t : ℝ) (n : ℕ) :
    CauchyData hB b n →L[ℝ] H₀ hB n × Lp (Vec n) 2 B.vol :=
  (eval hB t n).extendOfNorm (data hB b n)

theorem eval_bound (ht : t ∈ J b) :
    ‖eval hB t n f‖ ≤ Real.sqrt (propCost b) * ‖data hB b n f‖ := by
  have he := f.energy_bound ht
  rw [f.energy_eq] at he
  change ‖(f.Y t,f.P t)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt (propCost_pos b).le]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (propCost_pos b).le]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

theorem evolve_eq (ht : t ∈ J b) : evolve hB b t n (data hB b n f) = (f.Y t,f.P t) :=
  LinearMap.extendOfNorm_eq (f := eval hB t n) (dense_data b) ⟨_,fun u ↦ u.eval_bound ht⟩ f

theorem evolve_bound (ht : t ∈ J b) (u : CauchyData hB b n) :
    ‖evolve hB b t n u‖ ≤ Real.sqrt (propCost b) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (dense_data b) _ (fun f ↦ f.eval_bound ht) u

theorem evolve_tendsto {ι : Type*} {l : Filter ι} {F : ι → CauchyData hB b n}
    {u : CauchyData hB b n} (h : Tendsto F l (𝓝 u)) :
    TendstoUniformlyOn (fun i t ↦ evolve hB b t n (F i)) (fun t ↦ evolve hB b t n u) l (J b) := by
  have hh : Tendsto (fun i ↦ Real.sqrt (propCost b) * ‖u-F i‖) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).sub h).norm.const_mul (Real.sqrt (propCost b))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with i hi t ht
  rw [dist_eq_norm,← map_sub]
  exact (evolve_bound ht _).trans_lt hi

theorem evolve_cont (u : CauchyData hB b n) :
    ContinuousOn (fun t ↦ evolve hB b t n u) (J b) := by
  obtain ⟨f,hf⟩ := approximate u.1 u.2.1 u.2.2
  apply (evolve_tendsto hf).continuousOn
  apply Eventually.frequently
  filter_upwards with j
  exact ((f j).Y_cont b |>.prodMk (f j).P_cont.continuousOn).congr
    (fun t ht ↦ (f j).evolve_eq ht)

theorem evolve_initial (h : -b ≤ b) (u : CauchyData hB b n) :
    evolve hB b (-b) n u = (u.1,u.2.1) := by
  exact (dense_data b).induction_on u (isClosed_eq (evolve hB b (-b) n).continuous
    (continuous_fst.prodMk continuous_snd.fst)) fun f ↦ f.evolve_eq ⟨le_rfl,h⟩

end Traj

end RobustWave
