module

public import Solution.TrialSupport

/-! Real signed scalar ranges give the stated operator norm bound in the one-component equation. -/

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

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

variable {θ σ : ℝ} {V : ℝ × X → ℝ}

theorem abs_of_band {v : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hσ : σ = 1 ∨ σ = -1)
    (h : θ*M ≤ σ*v ∧ σ*v ≤ M) : |v| ≤ M := by
  have h' := (mul_nonneg hθ hM).trans h.1
  have h'' := h.2
  rcases hσ with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem band_inBall (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hσ : σ = 1 ∨ σ = -1)
    (h : V ∈ band B b θ σ M) : InBall B b M (scalar V) := by
  refine ⟨(continuous_id.smul (continuous_const (y := ContinuousLinearMap.id ℝ (Vec 1)))).comp_aestronglyMeasurable h.1,?_⟩
  filter_upwards [h.2] with z hz
  rw [scalar,norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one]
  exact abs_of_band hθ hM hσ hz

end RobustWave
