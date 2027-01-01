module

public import Solution.RowCalculus

/-! Coordinate shifted operator, principal coefficients, and the first-order product correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}


structure Model (d : ℕ) where
  A : Fin d → Fin d → Vec d → ℝ
  B : Fin d → Vec d → ℝ
  reg : ∀ i j, Sm (A i j)
  smooth : ∀ i, Sm (B i)
  symm : ∀ i j, A i j = A j i

namespace Model
variable (P : Model d)
def high (f : V → ℝ) := ∑ i, ∑ j, P.A i j * δ (e i) (δ (e j) f)
def low (f : V → ℝ) := ∑ i, P.B i * δ (e i) f
def op (f : V → ℝ) := f - (P.high f + P.low f)
def corr (r f : V → ℝ) := (P.op r - r)*f -
  ∑ i, ∑ j, ((fun _ ↦ (2:ℝ)) * P.A i j * δ (e i) r) * δ (e j) f

theorem high_reg (hf : Sm f) : Sm (P.high f) :=
  total fun i ↦ total fun j ↦ times (P.reg i j) (δ_reg (δ_reg hf _) _)
theorem low_reg (hf : Sm f) : Sm (P.low f) :=
  total fun i ↦ times (P.smooth i) (δ_reg hf _)
theorem op_reg (hf : Sm f) : Sm (P.op f) :=
  less hf (plus (P.high_reg hf) (P.low_reg hf))
theorem corr_coef (hr : Sm r) (i j : I) :
    Sm ((fun _ ↦ (2:ℝ)) * P.A i j * δ (e i) r) :=
  times (times contDiff_const (P.reg i j)) (δ_reg hr _)
theorem corr_reg (hr : Sm r) (hf : Sm f) : Sm (P.corr r f) :=
  less (times (less (P.op_reg hr) hr) hf)
    (total fun i ↦ total fun j ↦ times (P.corr_coef hr i j) (δ_reg hf _))

theorem op_sub (hf : Sm f) (hg : Sm g) : P.op (f-g) = P.op f - P.op g := by
  simp only [op,high,low,δ_sub hf hg,δ_sub (δ_reg hf _) (δ_reg hg _),mul_sub,
    Finset.sum_sub_distrib]
  abel

theorem op_smul (hf : Sm f) (c : ℝ) : P.op (c • f) = c • P.op f := by
  simp only [op,high,low,δ_scale hf,δ_scale (δ_reg hf _),smul_sub,smul_add,
    Finset.smul_sum,mul_smul_comm]

theorem corr_add (_hr : Sm r) (hf : Sm f) (hg : Sm g) :
    P.corr r (f+g) = P.corr r f + P.corr r g := by
  simp only [corr,δ_add hf hg,mul_add,Finset.sum_add_distrib]
  abel

theorem product (hr : Sm r) (hf : Sm f) :
    P.op (r*f) = r*P.op f + P.corr r f := by
  have he : (∑ i, ∑ j, P.A i j * (δ (e j) r * δ (e i) f)) =
      ∑ i, ∑ j, P.A i j * (δ (e i) r * δ (e j) f) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [P.symm i j]
  have h₂ (u v : V) : δ u (δ v (r*f)) =
      r * δ u (δ v f) + f * δ u (δ v r) +
        δ u r * δ v f + δ v r * δ u f := by
    rw [δ_mul hr hf,δ_add (times hr (δ_reg hf _)) (times hf (δ_reg hr _)),
      δ_mul hr (δ_reg hf _),δ_mul hf (δ_reg hr _)]
    ring
  have hh : P.high (r*f) = r * P.high f + f * P.high r +
      (∑ i, ∑ j, ((fun _ ↦ (2:ℝ)) * P.A i j * δ (e i) r) * δ (e j) f) := by
    simp only [high,h₂,mul_add,Finset.sum_add_distrib,he]
    rw [show (fun _ : V ↦ (2:ℝ)) = 1+1 by ext; simp; norm_num]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hl : P.low (r*f) = r * P.low f + f * P.low r := by
    simp only [low,δ_mul hr hf,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [op,hh,hl,corr,op,op]
  ring
end Model

end Recovery

end RobustWave
