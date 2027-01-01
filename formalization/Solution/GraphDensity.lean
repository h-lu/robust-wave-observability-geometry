module

public import Solution.PieceApprox
public import Solution.Reassembly

/-! The image of the smooth Dirichlet test core under 1 − Δ is dense in L². This is for the original metric, measures and manifold, with no convexity required. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))


variable {n : ℕ} {u : X → Vec n} {x : X} {y : Vec (m+1)}

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

open TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix NNReal Distributions
variable {C : Piece B} {hB : Admissible B} {f : Vec (m+1) → ℝ}
    {A : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    [T2Space X] [BorelSpace X]

variable [SecondCountableTopology X]
open Core

theorem Core.resolvent_bound (hB : Admissible B) (F : Lp (Vec n) 2 B.vol) :
    GraphBound hB (H₀.value hB n ((H₀.value hB n).adjoint F)) := by
  obtain ⟨U,hU⟩ := sequence_dense (dense_embed hB n) ((H₀.value hB n).adjoint F)
  obtain ⟨T,C,hC⟩ := hB.pieces
  have hv : Tendsto (fun j ↦ valL hB n (U j)) atTop
      (𝓝 (H₀.value hB n ((H₀.value hB n).adjoint F))) := by
    simpa only [Function.comp_def,H₀.value_embed] using
      ((H₀.value hB n).continuous.tendsto _).comp hU
  apply GraphApprox.limit _ hv
  have hh : (fun j ↦ valL hB n (U j)) =
      ∑ i, ∑ k, (fun j ↦ (C i).part k (U j)) := by
    ext j : 1
    rw [regroup C hC]
    simp only [Finset.sum_apply]
  rw [hh]
  exact GraphApprox.sum _ fun i ↦ GraphApprox.sum _ fun k ↦ (C i).graph_part F hU k

section
variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec d) Y]
  [MeasurableSpace Y] {D : Body d Y} [IsManifold 𝓘(ℝ, Vec d) ∞ Y]
  [T2Space Y] [BorelSpace Y] [SecondCountableTopology Y]

theorem Core.dense_shift (hB : Admissible D) (n : ℕ) :
    DenseRange (shift hB n) := by
  apply (graph_criterion hB n).mpr
  cases d with
  | zero => exact False.elim (by have := hB.1; omega)
  | succ m => exact resolvent_bound hB

theorem Core.resolvent_seq (hB : Admissible D) (F : Lp (Vec n) 2 D.vol) :
    ∃ u : ℕ → Core hB n, Tendsto (fun j ↦ shift hB n (u j)) atTop (𝓝 F) ∧
      Tendsto (fun j ↦ embed hB n (u j)) atTop (𝓝 ((H₀.value hB n).adjoint F)) :=
  graph_seq (dense_shift hB n)

end

end RobustWave
