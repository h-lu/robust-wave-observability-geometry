module

public import Solution.Reassembly
public import Solution.PieceSobolev
public import TauCeti.Analysis.Sobolev.RellichKondrachov

/-! Compactness of the audited Dirichlet completion in L², for every admissible body and every finite number of real components. Only the local Euclidean embedding invokes Tau Ceti. -/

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

namespace Piece
variable (C : Piece B)

open TauCeti
variable [T2Space X] [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}

set_option maxHeartbeats 800000 in
theorem compact_part (hB : Admissible B) (i : Fin n) :
    IsCompactOperator (C.part i : Core hB n → Lp (Vec n) 2 B.vol) := by
  have hc := W1p0.isCompactOperator_valueL (mu := volume) (Omega := C.Ω) (p := 2)
    (by norm_num) C.bounded
  let F := W1p0.valueL ∘ C.sobCLM hB i
  have hF : IsCompactOperator F := hc.comp_clm (C.sobCLM hB i)
  obtain ⟨D,hD,h⟩ := C.part_le hB i (g := F) (fun u ↦ C.sob_val i u)
  exact compact_of_distance_le hF hD h

end Piece


variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

theorem Core.compact_piecewise (hB : Admissible B) (n : ℕ) :
    IsCompactOperator (Core.valL hB n) := by
  obtain ⟨T,C,hC⟩ := hB.pieces
  rw [Core.regroup C hC]
  exact compact_finsum _ fun i ↦ compact_finsum _ fun k ↦ (C i).compact_part hB k

section
variable {d : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Vec d) Y]
  [MeasurableSpace Y] {D : Body d Y} [IsManifold 𝓘(ℝ, Vec d) ∞ Y]
  [T2Space Y] [BorelSpace Y] [SecondCountableTopology Y]

theorem Core.compact (hB : Admissible D) (n : ℕ) :
    IsCompactOperator (Core.valL hB n) := by
  cases d with
  | zero => exact False.elim (by have := hB.1; omega)
  | succ m => exact Core.compact_piecewise hB n

theorem H₀.compact (hB : Admissible D) (n : ℕ) :
    IsCompactOperator (H₀.value hB n) := by
  apply compact_of_comp_dense (Core.embed hB n) (Core.dense_embed hB n) (H₀.value hB n).continuous
  simp only [Function.comp_def,H₀.value_embed]
  exact Core.compact hB n

end

end RobustWave
