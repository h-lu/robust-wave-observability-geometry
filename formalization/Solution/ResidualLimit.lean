module

public import Solution.BandLimit

/-! Dominated convergence for the residual at a fixed smooth trajectory. Full initial data and measurements need no derivative bounds on the approximants. -/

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

namespace Traj
theorem residual_limit {V : ℝ × X → ℝ} {W : ℕ → ℝ × X → ℝ}
    (f : Traj hB 1) (hv : InBall B b M (scalar V))
    (hw : ∀ j, InBall B b M (scalar (W j)))
    (h : ∀ᵐ z ∂μ, Tendsto (fun j ↦ W j z) atTop (𝓝 (V z))) :
    Tendsto (fun j ↦ l2 μ (residual B (scalar (W j)) f.field))
      atTop (𝓝 (l2 μ (residual B (scalar V) f.field))) := by
  let H₁ := fun z ↦ (M*‖f.field z‖+‖waveOp B f.field z‖)^2
  have hi : Integrable H₁ μ := hB.slab_int _ (((continuous_const.mul f.reg.continuous.norm).add
    (hB.waveOp_reg f.reg).continuous.norm).pow 2)
  have ht : Tendsto (fun j ↦ ∫ z, ‖residual B (scalar (W j)) f.field z‖^2 ∂μ)
      atTop (𝓝 (∫ z, ‖residual B (scalar V) f.field z‖^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence H₁
      (fun j ↦ ((hw j).residual_mem f).norm.integrable_sq.aestronglyMeasurable)
      hi (fun j ↦ ?_) ?_
    · filter_upwards [(hw j).2] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [norm_neg]
      exact add_le_add ((scalar (W j) z).le_of_opNorm_le hz _) le_rfl
    filter_upwards [h] with z hz
    exact (((hz.smul (tendsto_const_nhds (x := f.field z))).sub
      (tendsto_const_nhds (x := -waveOp B f.field z))).norm.pow 2)
  simp_rw [← l2_sq (hv.residual_mem f),← l2_sq ((hw _).residual_mem f)] at ht
  simpa only [Real.sqrt_sq (l2_nonneg _ _)] using ht.sqrt
end Traj

end RobustWave
