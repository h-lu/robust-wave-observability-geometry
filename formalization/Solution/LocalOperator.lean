module

public import Solution.RayAiming
public import Solution.FlatJet

/-! Second-order scalar wave operator in a fixed chart and its principal form. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}


abbrev Slot (d : ℕ) := Option (Fin d)

structure Operator (d : ℕ) where
  coeff : Slot d → Slot d → Site d → ℝ
  drift : Slot d → Site d → ℝ
  reg : ∀ i j, Sm (coeff i j)
  smooth : ∀ i, Sm (drift i)
  symm : ∀ i j, coeff i j = coeff j i

namespace Operator
variable (P : Operator d)

def form (f g : Site d → ℝ) (z : Site d) :=
  ∑ i, ∑ j, P.coeff i j z * δ (basisST i) f z * δ (basisST j) g z

def box (f : Site d → ℝ) (z : Site d) :=
  (∑ i, ∑ j, P.coeff i j z * δ (basisST i) (δ (basisST j) f) z) +
  ∑ i, P.drift i z * δ (basisST i) f z

def defect (V f : Site d → ℝ) (z : Site d) := P.box f z - V z * f z

theorem box_reg (hf : Sm f) : Sm (P.box f) :=
  (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (P.reg i j).mul (δ_reg (δ_reg hf _) _)).add (ContDiff.sum fun i _ ↦
      (P.smooth i).mul (δ_reg hf _))

theorem swap (f g : Site d → ℝ) (z : Site d) : P.form f g z = P.form g f z := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [P.symm j i]; ring

theorem add (hf : Sm f) (hg : Sm g) (V : Site d → ℝ) (z : Site d) :
    P.defect V (f+g) z = P.defect V f z + P.defect V g z := by
  simp only [defect,box,δ_add hf hg,δ_add (δ_reg hf _) (δ_reg hg _),
    Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem scale (hf : Sm f) (V : Site d → ℝ) (z : Site d) (r : ℝ) :
    P.defect V (r • f) z = r * P.defect V f z := by
  simp only [defect,box,Select.dir_smul hf,Select.dir_smul (δ_reg hf _),Pi.smul_apply,smul_eq_mul,
    mul_add,mul_sub,Finset.mul_sum]
  simp only [mul_comm,mul_left_comm]

theorem product (hf : Sm f) (hg : Sm g) (V : Site d → ℝ) (z : Site d) :
    P.defect V (f*g) z = f z * P.box g z + g z * P.defect V f z + 2 * P.form f g z := by
  rw [two_mul,←P.swap g f z] -- split the two cross terms
  conv_rhs =>
    rhs
    rhs
    rw [P.swap]
  have h₂ (v w : Site d) : δ v (δ w (f*g)) z =
      f z * δ v (δ w g) z + δ w g z * δ v f z +
      (g z * δ v (δ w f) z + δ w f z * δ v g z) := by
    have ha : Sm (f * δ w g) := hf.mul (δ_reg hg _)
    have hb : Sm (g * δ w f) := hg.mul (δ_reg hf _)
    rw [δ_mul hf hg,δ_add ha hb,δ_mul hf (δ_reg hg _),δ_mul hg (δ_reg hf _)]
    rfl
  simp only [defect,box,form,h₂]
  simp only [δ_mul hf hg,Pi.add_apply,Pi.mul_apply]
  simp only [mul_add,Finset.sum_add_distrib]
  simp only [mul_sub,mul_add,Finset.mul_sum]
  simp only [mul_comm,mul_left_comm,mul_assoc]
  ring

end Operator

end Rays.Waves

end RobustWave
