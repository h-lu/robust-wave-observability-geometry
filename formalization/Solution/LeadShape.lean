module

public import Solution.LeadDerivatives

/-! At zero layer parameter, the angular Hessian and its derivative along the physical gradient are those of the two leading modes. -/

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
namespace Family
variable (P : Family E) {z : Point E}

theorem left_val (z : Point E) : P.a₁ z = P.A z.1 * Real.cos z.2.1 := by
  simp [a₁,atom,lift,mode,arg]
theorem right_val (z : Point E) : P.a₂ z = P.B z.1 * Real.cos z.2.2 := by
  simp [a₂,atom,lift,mode,arg]

theorem act (f : Field E) (he : P.ε z.1 = 0) :
    X (P.J.vec P.h) f z =
      P.J.v₁ P.h z * δ angX f z + P.J.v₂ P.h z * δ angY f z := by
  rw [P.J.X_vec,show P.J.ε z = 0 from he,zero_mul,zero_mul,zero_add]
  rfl

theorem grad₁ (he : P.ε z.1 = 0) : P.J.w₁ P.h z = δ angX P.a₁ z := by
  change δ angX P.h z = _
  rw [P.dx,Pi.add_apply,Pi.mul_apply,show lift P.ε z = 0 from he,zero_mul,add_zero]

theorem grad₂ (he : P.ε z.1 = 0) : P.J.w₂ P.h z = δ angY P.a₂ z := by
  change δ angY P.h z = _
  rw [P.dy,Pi.add_apply,Pi.mul_apply,show lift P.ε z = 0 from he,zero_mul,add_zero]

theorem pieces (he : P.ε z.1 = 0) (hz : P.h z = 0) : P.a₁ z + P.a₂ z = 0 := by
  rwa [P.hp,Pi.add_apply,Pi.mul_apply,show lift P.ε z = 0 from he,zero_mul,add_zero,
    Pi.add_apply] at hz

theorem remainder (he : P.ε z.1 = 0) (hf : Sm f) :
    X (P.J.vec P.h) (lift P.ε * f) z = 0 := by
  rw [P.act _ he,δ_lift_mul (w := angX) P.se hf rfl,
    δ_lift_mul (w := angY) P.se hf rfl,Pi.mul_apply,Pi.mul_apply,show lift P.ε z = 0 from he]
  ring

theorem diagonal (he : P.ε z.1 = 0) (hf : Sm f) (hg : Sm g) :
    X (P.J.vec P.h) (-f + lift P.ε * g) z = -X (P.J.vec P.h) f z := by
  rw [X_add (a := -f) (b := lift P.ε * g) _ (hf.neg.differentiable (by simp) z)
    (((lift_reg P.se).mul hg).differentiable (by simp) z),P.remainder he hg,add_zero]
  simp only [X,δ_neg,Pi.neg_apply]

theorem shape (he : P.ε z.1 = 0) (hz : P.h z = 0) :
    P.J.Shape P.h z (P.a₁ z) := by
  have h := P.pieces he hz
  have hh (u v : Point E) : Sm (δ u (δ v P.H.u)) := δ₂_reg P.H.wave.reg _ _
  have h1 : δ P.J.i (P.J.w₁ P.h) = -P.a₁ + lift P.ε * δ angX (δ angX P.H.u) := P.dxx
  have h2 : δ P.J.i (P.J.w₂ P.h) = lift P.ε * δ angX (δ angY P.H.u) := P.dxy
  have h3 : δ P.J.j (P.J.w₁ P.h) = lift P.ε * δ angY (δ angX P.H.u) := P.dyx
  have h4 : δ P.J.j (P.J.w₂ P.h) = -P.a₂ + lift P.ε * δ angY (δ angY P.H.u) := P.dyy
  have e : lift P.ε z = 0 := he
  constructor
  · simp [h1,e]
  · simp [h3,e]
  · simp [h2,e]
  · simp [h4,e]
    linarith
  · rw [h1,P.diagonal he P.sa₁ (hh _ _),P.act _ he,P.a₁j,P.grad₁ he]
    simp [mul_comm]
  · rw [h3,P.remainder he (hh _ _)]
  · rw [h2,P.remainder he (hh _ _)]
  · rw [h4,P.diagonal he P.sa₂ (hh _ _),P.act _ he,P.a₂i,P.grad₂ he]
    simp [mul_comm]

theorem third_mixed (he : P.ε z.1 = 0) :
    δ angY (δ angX (δ angX P.h)) z = 0 ∧ δ angX (δ angY (δ angY P.h)) z = 0 := by
  have hx : Sm (lift P.ε * δ angX (δ angX P.H.u)) :=
    (lift_reg P.se).mul (δ₂_reg P.H.wave.reg _ _)
  have hy : Sm (lift P.ε * δ angY (δ angY P.H.u)) :=
    (lift_reg P.se).mul (δ₂_reg P.H.wave.reg _ _)
  have e : lift P.ε z = 0 := he
  constructor
  · rw [P.dxx,δ_add (a := -P.a₁) P.sa₁.neg hx,δ_neg,P.a₁j,
      δ_lift_mul (w := angY) P.se (δ_reg (δ_reg P.H.wave.reg _) _) rfl]
    simp [e]
  · rw [P.dyy,δ_add (a := -P.a₂) P.sa₂.neg hy,δ_neg,P.a₂i,
      δ_lift_mul (w := angX) P.se (δ_reg (δ_reg P.H.wave.reg _) _) rfl]
    simp [e]

end Family

end Layer

end RobustWave
