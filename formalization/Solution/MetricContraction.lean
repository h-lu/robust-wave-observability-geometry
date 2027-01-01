module

public import Solution.CovariantChange

/-! The product cometric transformation, including time and all tensor slots. -/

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


def factor (p q : X) (z : ℝ × Vec d) (i j : Slot d) :=
  slot j (push p q z (basisST i))

theorem inverse_slot (B : Body d X) (h : z.2 ∈ (changeChart p q).source) (k l : Slot d) :
    ∑ i, ∑ j, inverseST B p z.2 i j * (factor p q z i k * factor p q z j l) =
      inverseST B q (trans p q z).2 k l := by
  cases k <;> cases l <;>
    simp [Fintype.sum_option,inverseST,factor,Lorentz.Repair.entry,push_eval h,basisST]
  exact inverse_change B h _ _

def product (B : Body d X) (p : X) (z : ℝ × Vec d) (a b : Tuple d n) :=
  ∏ i, inverseST B p z.2 (a i) (b i)
def coefficient (p q : X) (z : ℝ × Vec d) (a b : Tuple d n) :=
  ∏ i, factor p q z (a i) (b i)

theorem inverse_product (B : Body d X) (h : z.2 ∈ (changeChart p q).source) (a b : Tuple d n) :
    product B q (trans p q z) a b = ∑ i, ∑ j, product B p z i j *
      (coefficient p q z i a * coefficient p q z j b) := by
  unfold product
  simp_rw [←inverse_slot B h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [coefficient,Finset.prod_mul_distrib]

omit [IsManifold Iₑ ∞ X] [MeasurableSpace X] in
theorem expansion (hs : Multi H) (he : ∀ w, A w = H (push p q z ∘ w))
    (a : Tuple d n) : A (basisST ∘ a) =
      ∑ i, coefficient p q z a i * H (basisST ∘ i) := by
  rw [he,hs.expand]
  rfl

end Covariant

end RobustWave
