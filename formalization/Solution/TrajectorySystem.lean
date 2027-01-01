module

public import Solution.SystemDifference

/-! Embedding smooth trajectories in the same two Bochner equations that represent the original solutions. -/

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

theorem increment (ht : t ∈ J b) : f.U t - f.U (-b) = past b f.P t := by
  apply Core.value_ext (hB := hB)
  intro u
  have he := hB.pair_increment f.reg u.test.1.continuous ht
  have hs (s : ℝ) : pair B (dt f.field) s u.rep = ⟪f.P s,valL hB n u⟫ :=
    pair_L2 (f.P_ae s).symm u.valL_ae.symm
  have hv (s : ℝ) : pair B f.field s u.rep = ⟪f.U s,valL hB n u⟫ :=
    pair_L2 (f.U_ae s).symm u.valL_ae.symm
  simp_rw [hv,hs] at he
  rw [past_inner ht f.P_cont.continuousOn] at he
  rw [real_inner_comm,inner_sub_left,he,add_sub_cancel_left,real_inner_comm]

theorem shifted_eq (t : ℝ) :
    (T).adjoint (f.U t - f.lapTime t) = f.Y t := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (H₀.inner_embed y (atTime hB n t f)).symm

theorem Y_integral (ht : t ∈ J b) : past b f.Y t =
    (T).adjoint (past b f.U t - past b f.source t) -
      ((T).adjoint (f.P t) - (T).adjoint (f.P (-b))) := by
  have hacc : Continuous f.acc := (diff hB n f).P_cont
  have hl : f.source + f.acc = f.lapTime := by funext s; exact sub_add_cancel _ _
  have hc := f.source_cont.add hacc
  rw [hl] at hc
  have he : f.Y = (T).adjoint ∘ (f.U-f.lapTime) :=
    funext fun s ↦ (f.shifted_eq s).symm
  have he' : f.P t - f.P (-b) = past b f.acc t := (diff hB n f).increment ht
  rw [he,past_map ht (f.U_cont.sub hc).continuousOn,
    past_sub_cont ht f.U_cont.continuousOn hc.continuousOn,← map_sub,he',← map_sub]
  have hs : f.source = f.lapTime - f.acc := rfl
  rw [hs,past_sub_cont ht hc.continuousOn hacc.continuousOn]
  exact congrArg (T).adjoint (by abel)

theorem system (b : ℝ) : EnergySystem hB b f.Y f.P f.source := by
  refine ⟨f.Y_cont b,f.P_cont.continuousOn,?_⟩
  rw [show T ∘ f.Y = f.U from funext fun t ↦ f.Y_val t]
  refine ⟨f.U_cont.continuousOn,((T).adjoint.continuous.comp f.P_cont).continuousOn,
    memLp_time f.source_cont b,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
  · rw [f.increment ht,past_map ht f.P_cont.continuousOn]
  have hh := past_map ht (f.Y_cont b) (H₀.value hB n)
  rw [show T ∘ f.Y = f.U from funext fun t ↦ f.Y_val t, f.Y_integral ht] at hh
  exact hh

theorem energy_eq (t : ℝ) :
    smoothEnergy B 1 f.field t = ‖f.Y t‖^2 + ‖f.P t‖^2 := by
  rw [hB.energy_eq 1 f.reg,one_pow,one_mul,l2_norm_of_rep (f.P_ae t).symm,
    Y,LinearIsometry.norm_map,Core.norm_eq,h1,Real.sq_sqrt (by positivity),rep_atTime]
  exact add_right_comm _ _ _

theorem source_norm (b : ℝ) :
    l2 (slab B.vol b) (waveOp B f.field) = l2 (timeVol b) f.source := by
  have := hB.volumeFacts.finite
  have hh := (hB.cont_path (hB.waveOp_reg f.reg).continuous b).1
  have he := section_norm (μ := timeVol b) (ν := B.vol) hh.neg
    f.source_cont.aestronglyMeasurable (.of_forall fun t ↦ (f.source_ae t).symm)
  simpa only [l2,slab,timeVol,eLpNorm_neg] using he.2.symm

end Traj

end RobustWave
