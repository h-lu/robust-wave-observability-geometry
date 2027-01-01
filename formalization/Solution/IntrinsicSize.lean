module

public import Solution.MetricContraction

/-! Evaluation of the frozen tensor norm in any fixed chart containing the physical point. -/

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
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X] [MeasurableSpace X]
  {B : Body d X} {p q : X} {f : ℝ × X → ℝ} {x y : Vec d}
local notation "Iₑ" => 𝓘(ℝ, Vec d)
local notation "cₚ" => chartAt (Vec d) p
local notation "cₛ" => chartAt (Vec d) q
variable [IsManifold 𝓘(ℝ, Vec d) ∞ X]


def square (B : Body d X) (p : X) (z : ℝ × Vec d) (A : (Fin n → ℝ × Vec d) → ℝ) :=
  ∑ i : Tuple d n, ∑ j : Tuple d n, A (basisST ∘ i) * A (basisST ∘ j) * product B p z i j

theorem square_eq (B : Body d X) (h : z.2 ∈ (changeChart p q).source)
    (hs : Multi H) (he : ∀ w, A w = H (push p q z ∘ w)) :
    square B p z A = square B q (trans p q z) H := by
  let G := fun i j : Tuple d n × Tuple d n ↦ H (basisST ∘ j.1) * H (basisST ∘ j.2) *
    (product B p z i.1 i.2 * (coefficient p q z i.1 j.1 * coefficient p q z i.2 j.2))
  calc
    _ = ∑ i, ∑ j, G i j := by
      simp only [square,G,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [expansion hs he,expansion hs he,Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ j, ∑ i, G i j := Finset.sum_comm
    _ = _ := by
      simp only [square,G,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inverse_product B h]
      simp only [Finset.mul_sum]

theorem size_at (hB : Admissible B) {a : ℝ × X} (hx : a.2 ∈ (cₚ).source)
    (hf : ∀ᶠ y in 𝓝 (coord (d:=d) p a), SmAt (localField p f) y) (n : ℕ) :
    jetSize B f n a.1 a.2 = Real.sqrt (square B p (coord (d:=d) p a) (cov B p f n (coord (d:=d) p a))) := by
  let w := coord (d:=d) a.2 a
  have h : w.2 ∈ (changeChart a.2 p).source := changeChart_source hx
  have he : trans a.2 p w = coord (d:=d) p a :=
    Prod.ext (sub_zero _) (changeChart_center _ _)
  have hg : ∀ᶠ y in 𝓝 (trans a.2 p w), SmAt (localField p f) y := he.symm ▸ hf
  have ht : (trans a.2 p w).2 ∈ (cₚ).target := changeChart_target h
  have hs := square_eq B h (regular (f:=f) hB ht hg n).multi (change hB h hg n)
  rw [he] at hs
  exact congrArg Real.sqrt hs

end Covariant

end RobustWave
