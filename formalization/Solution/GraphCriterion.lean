module

public import Solution.GraphBound
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Criterion for graph density. In the reverse direction the datum is taken from the orthogonal complement itself. The adjoint of the actual embedding supplies the variational solution. -/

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


theorem sequence_dense {A E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {f : A → E} (hf : DenseRange f) (x : E) :
    ∃ u : ℕ → A, Tendsto (fun j ↦ f (u j)) atTop (𝓝 x) := by
  obtain ⟨v,hv,h⟩ := mem_closure_iff_seq_limit.mp (hf x)
  choose u hu using hv
  exact ⟨u,h.congr fun j ↦ (hu j).symm⟩

theorem H₀.adjoint_test (f : L) (u : Core hB n) :
    ⟪H₀.value hB n ((H₀.value hB n).adjoint f),shift hB n u⟫ =
      ⟪f,valL hB n u⟫ := by
  change ⟪_,u.shifted⟫ = _
  rw [← H₀.inner_embed,ContinuousLinearMap.adjoint_inner_left,H₀.value_embed]

@[simp] theorem H₀.adjoint_shift (u : Core hB n) :
    (H₀.value hB n).adjoint (shift hB n u) = embed hB n u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  refine ind (P := fun v ↦ ⟪(H₀.value hB n).adjoint (shift hB n u),v⟫ =
    ⟪embed hB n u,v⟫) v ?_ fun w ↦ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  rw [ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,shift_symmetric,shift_inner,
    LinearIsometry.inner_map_map]

theorem Core.graph_seq {f : L} (hd : DenseRange (shift hB n)) :
    ∃ u : ℕ → Core hB n, Tendsto (fun j ↦ shift hB n (u j)) atTop (𝓝 f) ∧
      Tendsto (fun j ↦ embed hB n (u j)) atTop (𝓝 ((H₀.value hB n).adjoint f)) := by
  obtain ⟨u,h⟩ := sequence_dense hd f
  refine ⟨u,h,?_⟩
  simpa only [Function.comp_def,H₀.adjoint_shift] using
    (H₀.value hB n).adjoint.continuous.continuousAt.tendsto.comp h

theorem Core.graph_criterion (hB : Admissible B) (n : ℕ) :
    DenseRange (shift hB n) ↔ ∀ f, GraphBound hB
      (H₀.value hB n ((H₀.value hB n).adjoint f)) := by
  constructor
  · intro hd f
    obtain ⟨u,hs,he⟩ := graph_seq (f := f) hd
    obtain ⟨M,hM⟩ := hs.norm.bddAbove_range
    refine ⟨u,M,?_,fun j ↦ hM (mem_range_self j)⟩
    simpa only [Function.comp_def,H₀.value_embed] using
      (H₀.value hB n).continuous.continuousAt.tendsto.comp he
  intro h
  change Dense (↑(LinearMap.range (shift hB n)) : Set (Lp (Vec n) 2 B.vol))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  exact (h f).orthogonal (H₀.adjoint_test f)
    (fun u ↦ (Submodule.mem_orthogonal _ _).mp hf _ (LinearMap.mem_range_self _ u))

end RobustWave
