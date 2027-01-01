module

public import Solution.ColumnRates

/-! Finite meshes on each band. The centers remember their band and the admissible direction data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

def sites (P : Region d) (J : ℝ) :=
  {z | P.band J z ∧ P.r/100 ≤ ‖z.2-P.p‖}

def gridCost (J : ℝ) := (30*P.M*Q.width J)^finrank ℝ (Flat d)
def gridStep (J : ℝ) := 1/(10*Q.width J)

theorem net (hj : 1 ≤ J) :
    ∃ A : Finset (Station P), (A.card:ℝ) ≤ Q.gridCost J ∧
      (∀ S ∈ A, S.J = J) ∧ ∀ z ∈ sites P J, ∃ S ∈ A, S.near Q z := by
  classical
  have hs : sites P J ⊆ closedBall 0 P.M := fun x hx ↦ by
    rw [mem_closedBall,dist_zero_right]
    exact hx.1.1.norm
  have h₁ := Q.width_high hj
  have h₂ := Q.width_pos hj
  have hr : 0 < Q.gridStep J := by unfold gridStep; positivity
  have hM : Q.gridStep J ≤ P.M := by
    apply le_trans _ P.large
    rw [gridStep,div_le_one (by positivity)]
    linarith
  obtain ⟨A,⟨ha,_,hh⟩,he⟩ := mesh hs hr hM
  let B : A → Station P := fun y ↦ ⟨J,y.1,(ha y.2).1,(ha y.2).2⟩
  refine ⟨A.attach.image B,?_,?_,?_⟩
  · have h' : (A.attach.image B).card ≤ A.card :=
      Finset.card_image_le.trans_eq Finset.card_attach
    have h'' : ((A.attach.image B).card:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast h'
    apply (h''.trans he).trans_eq
    unfold gridStep gridCost; congr 1; field_simp; ring
  · intro S hS
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hS
    rfl
  · intro x hx
    obtain ⟨y,hy,h⟩ := hh x hx
    exact ⟨B ⟨y,hy⟩, Finset.mem_image_of_mem B (Finset.mem_attach ..),h⟩

def row (j : ℕ) := (Q.net (show 1 ≤ (j:ℝ)+1 by simp)).choose

theorem row_card (j : ℕ) : ((Q.row j).card:ℝ) ≤ Q.gridCost (j+1) :=
  (Q.net (show 1 ≤ (j:ℝ)+1 by simp)).choose_spec.1

theorem row_index {j : ℕ} {S : Station P} (h : S ∈ Q.row j) : S.J = j+1 :=
  (Q.net (show 1 ≤ (j:ℝ)+1 by simp)).choose_spec.2.1 _ h

theorem row_hit {j : ℕ} (hz : z ∈ sites P (j+1)) : ∃ S ∈ Q.row j, S.near Q z :=
  (Q.net (show 1 ≤ (j:ℝ)+1 by simp)).choose_spec.2.2 z hz

theorem hit (hz : P.Active z) (he : P.r/100 ≤ ‖z.2-P.p‖) :
    ∃ j : ℕ, ∃ S ∈ Q.row j, S.near Q z := by
  have h₁ := Region.m_gt hz.2
  let j := ⌊P.m z - 1⌋₊
  have hl : (j:ℝ) ≤ P.m z - 1 := Nat.floor_le (by linarith)
  have hu : P.m z - 1 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨j,Q.row_hit ⟨⟨hz,by simp,by linarith,by linarith⟩,he⟩⟩

end Batch

end Packet

end RobustWave
