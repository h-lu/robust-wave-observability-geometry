module

public import Solution.StationaryCore
public import Solution.TensorRates

/-! Finite expansions of multilinear tensors in the time and space coordinate slots. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Covariant

open Lorentz.Repair Rays.Waves Packet
open Function (update)
open ContinuousMultilinearMap
variable {d n k : ℕ}
local notation "E" => ℝ × Vec d
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "slot" => Lorentz.Repair.entry
local notation "ML" n:max => MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) ℝ
local notation "CT" n:max => ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
variable {s t : ℝ} {v w : Fin n → ℝ × Vec d} {z u : ℝ × Vec d}
  {A H : (Fin n → ℝ × Vec d) → ℝ} {F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ}


def Multi (A : (Fin n → ℝ × Vec d) → ℝ) := ∃ T : ML n, ∀ v, A v = T v

theorem Multi.sub (h : Multi A) (g : Multi H) : Multi (fun v ↦ A v - H v) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨U,hu⟩ := g
  exact ⟨T-U,fun v ↦ congrArg₂ (· - ·) (ht v) (hu v)⟩

theorem Multi.sum {I : Type*} [Fintype I] {G : I → (Fin n → ℝ × Vec d) → ℝ}
    (h : ∀ i, Multi (G i)) : Multi (fun v ↦ ∑ i, G i v) := by
  unfold Multi at h
  choose M hm using h
  refine ⟨∑ i, M i,fun v ↦ ?_⟩
  simp [hm]

theorem Multi.plus (h : Multi A) (v : Fin n → E) (i : Fin n) (x y : E) :
    A (update v i (x+y)) = A (update v i x) + A (update v i y) := by
  obtain ⟨T,ht⟩ := h
  simp only [ht,T.map_update_add]

theorem Multi.expand (h : Multi A) (v : Fin n → E) :
    A v = ∑ a : Tuple d n, (∏ i, slot (a i) (v i)) * A (basisST ∘ a) := by
  obtain ⟨T,ht⟩ := h
  let g := fun i (j : Slot d) ↦ slot j (v i) • basisST j
  have he : v = fun i ↦ ∑ j, g i j := funext fun _ ↦ (components _).symm
  calc
    A v = T (fun i ↦ ∑ j, g i j) := (ht v).trans (congrArg T he)
    _ = _ := by
      rw [T.map_sum (α:=fun _ ↦ Slot d) g]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ht]
      exact T.map_smul_univ (fun i ↦ slot (a i) (v i)) (basisST ∘ a)

theorem Multi.expand_one (h : Multi A) (v : Fin n → E) (i : Fin n) (x : E) :
    A (update v i x) = ∑ a, slot a x * A (update v i (basisST a)) := by
  obtain ⟨T,ht⟩ := h
  rw [ht,←components x,T.map_update_sum]
  simp only [ht,T.map_update_smul,smul_eq_mul,components,RingHom.id_apply]

def probe (a : Tuple d n) : CT n :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun i ↦ slot (a i))

def represent (A : (Fin n → ℝ × Vec d) → ℝ) : CT n :=
  ∑ a : Tuple d n, A (basisST ∘ a) • probe a

theorem Multi.rep (h : Multi A) (v : Fin n → E) : represent A v = A v := by
  rw [represent,_root_.sum_apply,h.expand v]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

theorem represent_smooth (h : ∀ v, SmAt (fun x ↦ F x v) z) :
    SmAt (fun y ↦ represent (F y)) z := by
  exact ContDiffAt.sum (fun a _ ↦ (h (basisST ∘ a)).smul contDiffAt_const)

end Covariant

end RobustWave
