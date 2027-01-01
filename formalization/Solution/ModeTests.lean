module

public import Solution.GraphDensity
public import Solution.EnergyModes

/-! Simultaneous convergence of the smooth Dirichlet tests in energy and of their Laplacians in L² to the eigenmode data. -/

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

variable {hB : Admissible B} {u v w : X → Vec n}

namespace Modes
open Core
variable (D : Modes hB n)
local notation "L" => Lp (Vec n) 2 B.vol
local notation "H" => H₀ hB n
local notation "T" => H₀.value hB n


theorem adjoint_mode (i : D.idx) : (T).adjoint (D.κ i • D.b i) = D.U i := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,D.variational]

theorem tests (i : D.idx) :
    ∃ u : ℕ → Core hB n, Tendsto (fun j ↦ embed hB n (u j)) atTop (𝓝 (D.U i)) ∧
      Tendsto (fun j ↦ valL hB n (u j)) atTop (𝓝 (D.b i)) ∧
      Tendsto (fun j ↦ (u j).lapL) atTop (𝓝 ((1 - D.κ i) • D.b i)) := by
  obtain ⟨u,hs,he⟩ := Core.resolvent_seq hB (D.κ i • D.b i)
  rw [D.adjoint_mode] at he
  have hv : Tendsto (fun j ↦ valL hB n (u j)) atTop (𝓝 (D.b i)) := by
    simpa only [Function.comp_def,H₀.value_embed,D.val] using
      ((H₀.value hB n).continuous.tendsto _).comp he
  refine ⟨u,he,hv,?_⟩
  rw [sub_smul,one_smul]
  exact (hv.sub hs).congr fun j ↦ sub_sub_cancel _ _

end Modes

end RobustWave
