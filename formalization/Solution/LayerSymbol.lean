module

public import Solution.SeriesDeriv
public import Mathlib.NumberTheory.Real.Irrational

/-! The two normalized angular operators in the layer lemma. A mixed frequency is invertible for an irrational cross pairing, or for a nonzero pure cross term. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞

structure Symbol where
  diag : ℝ
  cross : ℝ
  valid : (diag = 1 ∧ Irrational cross) ∨ (diag = 0 ∧ cross ≠ 0)

namespace Symbol

variable (L : Symbol)

def value (p q : ℤ) : ℝ :=
  L.diag * (1-(p:ℝ)^2-(q:ℝ)^2) - 2 * L.cross * p * q

theorem mixed_ne (hp : p ≠ 0) (hq : q ≠ 0) : L.value p q ≠ 0 := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  unfold value
  rcases L.valid with ⟨he,hi⟩ | ⟨he,hi⟩
  · intro hz
    rw [he] at hz
    apply hi.ne_rational (1-p^2-q^2) (2*p*q)
    push_cast
    rw [eq_div_iff (by positivity)]
    linarith only [hz]
  rw [he,zero_mul,zero_sub]
  exact neg_ne_zero.mpr (by positivity)

def op (f : Field E) : Field E :=
  (fun _ ↦ L.diag) * (f + δ₂ angX angX f + δ₂ angY angY f) +
    (fun _ ↦ 2*L.cross) * δ₂ angX angY f

theorem op_reg (hf : Sm f) : Sm (L.op f) :=
  (contDiff_const.mul ((hf.add (δ₂_reg hf _ _)).add (δ₂_reg hf _ _))).add
    (contDiff_const.mul (δ₂_reg hf _ _))

theorem op_add (hf : Sm f) (hg : Sm g) : L.op (f+g) = L.op f + L.op g := by
  unfold op
  simp only [δ₂_add hf hg]; ring

theorem op_scale (ha : Sm a) (hf : Sm f) : L.op (lift a * f) = lift a * L.op f := by
  unfold op
  have h₁ : (angX (E := E)).1 = 0 := rfl
  have h₂ : (angY (E := E)).1 = 0 := rfl
  rw [δ₂_lift_mul ha hf h₁ h₁,δ₂_lift_mul ha hf h₂ h₂,δ₂_lift_mul ha hf h₁ h₂]
  ring

theorem op_atom (ha : Sm a) (p q : ℤ) :
    L.op (atom a p q) = atom (fun x ↦ a x * L.value p q) p q := by
  rw [atom,L.op_scale ha (mode_reg _ _)]
  unfold op
  rw [δ₂_mode,δ₂_mode,δ₂_mode]
  ext x
  simp only [Pi.mul_apply,Pi.add_apply,lift,atom,value,arg,angX,angY]
  ring

@[simp] theorem op_zero : L.op (0:Field E) = 0 := by
  simpa using (L.op_add (f := (0:Field E)) (g := 0) contDiff_const contDiff_const).symm

theorem op_lead (hA : Sm A) (hB : Sm B) : L.op (lead A B) = 0 := by
  change L.op (atom A 1 0 + atom B 0 1) = 0
  rw [L.op_add (f := atom A 1 0) (g := atom B 0 1) ((lift_reg hA).mul (mode_reg _ _)) ((lift_reg hB).mul (mode_reg _ _)),
    L.op_atom hA,L.op_atom hB]
  ext
  simp [atom,lift,value]

end Symbol

end Layer

end RobustWave
