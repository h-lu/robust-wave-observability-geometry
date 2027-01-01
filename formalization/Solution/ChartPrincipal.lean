module

public import Solution.ChartOperator

/-! The raised spatial covector generates precisely the transport field, including the time component. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

namespace Waves
open Layer Lorentz.Repair
variable {z : Site d} {a b : ℝ × X → ℝ} {f g : Site d → ℝ} {P : Operator d} {T : Tube d}
    {r : ℝ × X} {ξ : Vec d}


theorem Matches.form (h : Matches P B p z) (f g : Site d → ℝ) :
    P.form f g z =
      (∑ i, ∑ j, (metric B p z.2)⁻¹ i j * δ (0,axis i) f z * δ (0,axis j) g z) -
        δ (1,0) f z * δ (1,0) g z := by
  simp only [Operator.form,h.coeff,Fintype.sum_option,principal,basisST,zero_mul,Finset.sum_const_zero]
  ring_nf

theorem lift_sharp (B : Body d X) (p : X) (y : Vec d) (l : Vec d →L[ℝ] ℝ) :
    ((1,sharp B p y l) : Site d) = (1,0) +
      ∑ i, ∑ j, ((metric B p y)⁻¹ i j * l (axis j)) • ((0,axis i) : Site d) := by
  apply Prod.ext <;> simp [sharp,Prod.fst_sum,Prod.snd_sum]

theorem Matches.light (h : Matches P B p z) {l : Vec d →L[ℝ] ℝ}
    (he : ∀ u : Site d, δ u f z = l u.2 - u.1) (g : Site d → ℝ) :
    P.form f g z = δ (1,sharp B p z.2 l) g z := by
  rw [P.swap,h.form,lift_sharp]
  simp only [he,map_zero,sub_zero,zero_sub,mul_neg,mul_one,sub_neg_eq_add]
  simp only [δ,map_sum,map_add,map_smul,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc,add_comm]

theorem Matches.null (h : Matches P B p z) {l : Vec d →L[ℝ] ℝ}
    (he : ∀ u : Site d, δ u f z = l u.2 - u.1)
    (hl : l (sharp B p z.2 l) = 1) : P.form f f z = 0 := by
  rw [h.light he,he,hl,sub_self]

theorem Matches.box (h : Matches P B p z) (f : Site d → ℝ) :
    P.box f z =
      (∑ i, ∑ j, (metric B p z.2)⁻¹ i j *
        (δ (0,axis i) (δ (0,axis j) f) z -
          ∑ k, gamma B p z.2 (axis i) (axis j) k * δ (0,axis k) f z)) -
        δ (1,0) (δ (1,0) f) z := by
  simp only [Operator.box,h.coeff,h.lower,Fintype.sum_option,principal,drift,basisST,
    zero_mul,Finset.sum_const_zero,neg_mul,one_mul,Finset.sum_neg_distrib,zero_add,add_zero,
    mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [show (∑ k, ∑ i, ∑ j, (metric B p z.2)⁻¹ i j *
    (gamma B p z.2 (axis i) (axis j) k * δ (0,axis k) f z)) =
    ∑ i, ∑ j, ∑ k, (metric B p z.2)⁻¹ i j *
    (gamma B p z.2 (axis i) (axis j) k * δ (0,axis k) f z) from by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  ring_nf

end Waves

end Rays

end RobustWave
