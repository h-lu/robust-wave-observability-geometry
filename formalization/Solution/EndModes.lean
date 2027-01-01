module

public import Solution.Perturbation

/-! Subtract the scalar multiplier for the two pure end zones before iterating. The remaining two coefficients both vanish on both zones. -/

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

structure Ends (A B : E → ℝ) (K : Set E) : Prop where
  left : ContDiff ℝ ∞ A
  right : ContDiff ℝ ∞ B
  sum : A+B = 1
  pure : ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ K = U ∪ V ∧ EqOn A 0 U ∧ EqOn B 0 V

namespace Ends
variable (h : Ends A B K)
include h

theorem reg : Sm (lead A B) :=
  ((lift_reg h.left).mul (mode_reg _ _)).add ((lift_reg h.right).mul (mode_reg _ _))

theorem isOpen : IsOpen K := by
  obtain ⟨_,_,hu,hv,rfl,_⟩ := h.pure
  exact hu.union hv

theorem initial (R : Perturbation E) :
    ∃ v f : Field E, Series ∅ 0 v ∧ Series K 1 f ∧ R.op (lead A B) = v * lead A B + f := by
  let c := R.term A 1 0
  let d := R.term B 0 1
  let w := c*B - d*A
  have hc : Sm c := R.term_reg h.left _ _
  have hd : Sm d := R.term_reg h.right _ _
  have hw : Sm w := (hc.mul h.right).sub (hd.mul h.left)
  have hz : EqOn w 0 K := by
    obtain ⟨U,V,hu,hv,rfl,ha,hb⟩ := h.pure
    rintro x (hx|hx)
    · have he : c x = 0 := R.term_zero ha hu 1 0 hx
      simp [w,he,ha hx]
    have he : d x = 0 := R.term_zero hb hv 0 1 hx
    simp [w,he,hb hx]
  have hv : Series ∅ 0 (lift (c+d)) := by
    simpa only [atom,mode_zero,mul_one] using
      (Series.term 0 0 (k := 0) (a := c+d) (by unfold Tag; decide) (hc.add hd) (eqOn_empty _ _))
  refine ⟨_,_,hv,(Series.term 1 0 (k := 1) (by unfold Tag; decide) hw hz).sub
    (.term 0 1 (by unfold Tag; decide) hw hz),?_⟩
  change R.op (atom A 1 0 + atom B 0 1) = _
  rw [R.op_add (f := atom A 1 0) (g := atom B 0 1)
    ((lift_reg h.left).mul (mode_reg _ _)) ((lift_reg h.right).mul (mode_reg _ _)),
    R.op_atom h.left,R.op_atom h.right]
  have he : lift B = 1 - lift A := eq_sub_of_add_eq' (congrArg lift h.sum)
  change atom c 1 0 + atom d 0 1 = _
  rw [show lift (c+d) = lift c + lift d from rfl,
    show atom w 1 0 = (lift c * lift B - lift d * lift A) * mode 1 0 from rfl,
    show atom w 0 1 = (lift c * lift B - lift d * lift A) * mode 0 1 from rfl,lead,he]
  unfold atom
  ring

end Ends

end Layer

end RobustWave
