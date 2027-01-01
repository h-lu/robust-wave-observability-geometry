module

public import Solution.EnergyApproximation

/-! Dense smooth trajectories at the displacement regularity. The initial velocity is approximated in the Riesz representation of the dual space. -/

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
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

open Traj

theorem H₀.dense_adjoint (hB : Admissible B) (n : ℕ) :
    DenseRange (H₀.value hB n).adjoint := by
  change Dense ((H₀.value hB n).adjoint.range : Set (H₀ hB n))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← ContinuousLinearMap.orthogonal_ker,
    LinearMap.ker_eq_bot.mpr (show Function.Injective (H₀.value hB n).toLinearMap from H₀.value_injective hB n),Submodule.bot_orthogonal_eq_top]

theorem Traj.weak_data (b : ℝ) (u : L) (z : H) (f : TimeL2 b L) :
    ∃ a : ℕ → Traj hB n, Tendsto (fun j ↦ ((a j).U (-b),(T).adjoint ((a j).P (-b)),
      (data hB b n (a j)).2.2)) atTop (𝓝 (u,z,f)) := by
  have hd := (H₀.dense_value hB n).prodMap ((H₀.dense_adjoint hB n).prodMap
    (denseRange_id (X := TimeL2 b L)))
  have he := hd.comp (dense_data (hB := hB) (n := n) b)
    ((T).continuous.prodMap ((T).adjoint.continuous.prodMap continuous_id))
  obtain ⟨a,ha⟩ := sequence_dense he (u,z,f)
  change Tendsto (fun j ↦ ((T) ((a j).Y (-b)),(T).adjoint ((a j).P (-b)),
    (data hB b n (a j)).2.2)) atTop (𝓝 (u,z,f)) at ha
  simp only [Y_val] at ha
  exact ⟨a,ha⟩

theorem WeakSystem.stable (h : WeakSystem hB b U Z F) (ht : t ∈ J b) :
    ‖U t‖^2 + ‖Z t‖^2 ≤ forcingBound b 1 (‖U (-b)‖^2 + ‖Z (-b)‖^2) (l2 𝕞 F) := by
  simpa only [l2_norm h.source] using
    h.forced (M := 0) le_rfl (by norm_num : (1:ℝ)^2 = 1+0) le_rfl h.source.norm
      (by simp) ht

theorem WeakSystem.approximate (h : WeakSystem hB b U Z F) :
    ∃ a : ℕ → Traj hB n, TendstoUniformlyOn (fun j ↦ (a j).U) U atTop (J b) ∧
      Tendsto (fun j ↦ l2 (timeVol b) ((a j).source - F)) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := Traj.weak_data b (U (-b)) (Z (-b)) (h.source.toLp F)
  have hf : Tendsto (fun j ↦ l2 (timeVol b) ((a j).source - F)) atTop (𝓝 0) := by
    simp_rw [fun j ↦ l2_dist ((a j).data_ae b).symm h.source.coeFn_toLp.symm]
    exact tendsto_iff_dist_tendsto_zero.mp (continuous_snd.snd.continuousAt.tendsto.comp ha)
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_fst.continuousAt.tendsto.comp ha)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp (continuous_snd.fst.continuousAt.tendsto.comp ha)
  have ht : Tendsto (fun j ↦ forcingBound b 1
      (‖(a j).U (-b)-U (-b)‖^2 + ‖(T).adjoint ((a j).P (-b))-Z (-b)‖^2)
      (l2 (timeVol b) ((a j).source - F))) atTop (𝓝 0) := by
    unfold forcingBound
    simpa using! ((((h₁.pow 2).add (h₂.pow 2)).add
      ((hf.pow 2).const_mul 2)).mul_const (Real.exp (18*1*b)))
  refine ⟨a,Metric.tendstoUniformlyOn_iff.mpr ?_,hf⟩
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with j hj t hmem
  have hw := ((a j).system b).weak
  rw [show T ∘ (a j).Y = (a j).U from funext ((a j).Y_val)] at hw
  have hb := ((hw.sub h).stable hmem).trans_lt hj
  rw [dist_comm,dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hb)

end RobustWave
