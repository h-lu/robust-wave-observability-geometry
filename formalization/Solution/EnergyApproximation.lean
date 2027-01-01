module

public import Solution.GradientCompletion
public import Solution.TraceUnique

/-! Every forced energy system has a smooth Dirichlet approximating sequence, with uniform convergence of both energy paths, L² convergence of residuals and of the full wall trace. -/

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
namespace EnergySystem

theorem approximate (h : EnergySystem hB b Y P F) (hb : 0 < b) :
    ∃ f : ℕ → Traj hB n, TendstoUniformlyOn (fun j ↦ (f j).Y) Y atTop (J b) ∧
      TendstoUniformlyOn (fun j ↦ (f j).P) P atTop (J b) ∧
      Tendsto (fun j ↦ l2 (timeVol b) ((f j).source - F)) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ wallMap hB b n (f j)) atTop (𝓝 (normalOp hB b n h.record)) := by
  obtain ⟨f,hf⟩ := Traj.approximate h.record.1 h.record.2.1 h.record.2.2
  have he := Traj.evolve_tendsto hf
  refine ⟨f,?_,?_,?_,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (uniformContinuous_fst.comp_tendstoUniformlyOn he) ε hε] with j hj t ht
    have hh := hj t ht
    simp only [Function.comp_apply,(f j).evolve_eq ht] at hh
    rwa [← (h.evolve_eq ht).1]
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (uniformContinuous_snd.comp_tendstoUniformlyOn he) ε hε] with j hj t ht
    have hh := hj t ht
    simp only [Function.comp_apply,(f j).evolve_eq ht] at hh
    rwa [← (h.evolve_eq ht).2]
  · simp_rw [fun j ↦ l2_dist ((f j).data_ae b).symm h.record_ae.symm]
    exact tendsto_iff_dist_tendsto_zero.mp (continuous_snd.snd.continuousAt.tendsto.comp hf)
  exact ((normalOp hB b n).continuous.continuousAt.tendsto.comp hf).congr fun j ↦
    (f j).normalOp_smooth hb

theorem h1_path {g : ℝ × X → ℝ}
    (h : EnergySystem hB b Y P F) (hb : 0 < b)
    (hw : PathL2 B.vol b w) (hg : PathL2 B.vol b g)
    (hu : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] T (Y t))
    (hq : ∀ t ∈ J b, (fun x ↦ g (t,x)) =ᵐ[B.vol] H₀.len hB n (Y t)) :
    PathH1Zero B b w g := by
  obtain ⟨f,hf,_⟩ := h.approximate hb
  refine ⟨hw,hg,fun j r x ↦ (f j).field (r,x),fun j ↦ ⟨(f j).reg,fun t _ ↦ (f j).test t⟩,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp hf (ε/2) (half_pos hε))
  refine ⟨N,fun j hj t ht ↦ ?_⟩
  have ha : dist ((f j).Y t) (Y t) < ε/2 := (dist_comm _ _).trans_lt (hN j hj _ ht)
  have ha' := ha.trans (half_lt_self hε)
  have h₁ : (fun x ↦ (f j).field (t,x)) =ᵐ[B.vol] T ((f j).Y t) := by
    rw [Y_val]
    exact ((f j).U_ae t).symm
  have h₂ : gradSize B (fun x ↦ (f j).field (t,x)) =ᵐ[B.vol] H₀.len hB n ((f j).Y t) := by
    rw [Traj.Y,H₀.len_embed]
    exact (atTime hB n t (f j)).len_ae.symm
  refine ⟨(l2_dist h₁ (hu t ht)).trans_lt
    (((H₀.value_lip hB n).dist_le_mul _ _).trans_lt (by simpa using ha')),
    (l2_dist h₂ (hq t ht)).trans_lt
    (((H₀.len_lip hB n).dist_le_mul _ _).trans_lt (by simpa using ha')),fun k hk ↦ ?_⟩
  refine (grad_dist_le (atTime hB n t (f j)) (atTime hB n t (f k))).trans_lt ?_
  exact (dist_triangle ((f j).Y t) (Y t) ((f k).Y t)).trans_lt
    ((add_lt_add ha (hN k hk t ht)).trans_eq (add_halves ε))

end EnergySystem

end RobustWave
