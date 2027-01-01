module

public import Solution.GraphCriterion

/-! Bounded approximants to a sequence of L² functions can be combined before taking the limit of a finite partition of unity. -/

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

open Core
local notation "L" => Lp (Vec n) 2 B.vol

def GraphApprox (hB : Admissible B) (z : ℕ → Lp (Vec n) 2 B.vol) : Prop :=
  ∃ (u : ℕ → Core hB n) (M : ℝ),
    Tendsto (fun j ↦ valL hB n (u j) - z j) atTop (𝓝 0) ∧ ∀ j, ‖shift hB n (u j)‖ ≤ M

namespace GraphApprox

theorem zero (hB : Admissible B) (n : ℕ) :
    GraphApprox hB (0 : ℕ → Lp (Vec n) 2 B.vol) :=
  ⟨fun _ ↦ 0,0,by simp,fun j ↦ by simp⟩

theorem add {z w : ℕ → L} (hz : GraphApprox hB z) (hw : GraphApprox hB w) :
    GraphApprox hB (z + w) := by
  obtain ⟨U,M,hU,hM⟩ := hz
  obtain ⟨V,N,hV,hN⟩ := hw
  refine ⟨fun j ↦ U j + V j,M + N,?_,fun j ↦ ?_⟩
  · simpa only [map_add,Pi.add_apply,add_sub_add_comm,zero_add] using hU.add hV
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hM j) (hN j))

theorem sum {ι : Type*} [Fintype ι] (z : ι → ℕ → L) (h : ∀ i, GraphApprox hB (z i)) :
    GraphApprox hB (∑ i, z i) :=
  Finset.sum_induction z (GraphApprox hB) (fun _ _ ↦ add) (zero hB n) (fun i _ ↦ h i)

theorem limit {z : ℕ → L} {w : L} (h : GraphApprox hB z) (hz : Tendsto z atTop (𝓝 w)) :
    GraphBound hB w := by
  obtain ⟨u,M,hu,hM⟩ := h
  exact ⟨u,M,by simpa only [sub_add_cancel,zero_add] using hu.add hz,hM⟩

end GraphApprox

end RobustWave
