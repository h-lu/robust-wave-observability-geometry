module

public import Solution.DataDensity
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Bounds relative to the data map, on energy slices and in the exact boundary L² space. -/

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


def propCost (b : ℝ) := 4 * Real.exp (18*b)

theorem propCost_pos (b : ℝ) : 0 < propCost b := by unfold propCost; positivity

theorem source_data_norm (b : ℝ) : l2 (timeVol b) f.source = ‖(data hB b n f).2.2‖ :=
  l2_norm_of_rep (f.data_ae b).symm

theorem energy_bound (ht : t ∈ J b) :
    smoothEnergy B 1 f.field t ≤ propCost b * ‖data hB b n f‖^2 := by
  rw [f.energy_eq]
  refine ((f.system b).stable ht).trans ?_
  have h₁ := norm_fst_le (data hB b n f)
  have h₂ := (norm_fst_le (data hB b n f).2).trans (norm_snd_le _)
  have h₃ := (f.source_data_norm b).le.trans ((norm_snd_le (data hB b n f).2).trans (norm_snd_le _))
  change ‖f.Y (-b)‖ ≤ _ at h₁
  change ‖f.P (-b)‖ ≤ _ at h₂
  unfold forcingBound propCost
  rw [one_pow,one_mul,mul_one,mul_right_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
    pow_le_pow_left₀ (l2_nonneg _ _) h₃ 2]

def wallCost (R : RellichField B) (b : ℝ) :=
  Real.sqrt ((2*R.K*(1 + volume.real (J b)) * propCost b + 1) / R.c)

theorem wall_bound (R : RellichField B) (hb : 0 < b) :
    l2 (slab B.area b) (traceD B f.field) ≤ wallCost R b * ‖data hB b n f‖ := by
  have h := R.trace_bound hB f.reg (fun r _ ↦ f.wall r) hb (fun _ ↦ f.energy_bound)
  rw [f.source_norm] at h
  have h₃ := (f.source_data_norm b).le.trans ((norm_snd_le (data hB b n f).2).trans (norm_snd_le _))
  have hp := R.pos
  have hk := zero_le_one.trans R.one
  have hg := propCost_pos b
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h,pow_le_pow_left₀ (l2_nonneg _ _) h₃ 2]

end Traj

end RobustWave
