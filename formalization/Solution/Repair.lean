module

public import Solution.Denominator

/-! Finite order correction in Appendix C. Moving three derivatives by the product rule suffices to cancel the residual modulo the wave. -/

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
/-- Smooth data for correcting an error along the scaled physical gradient. -/
structure Repair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  w : E → E
  h : E → ℝ
  F : E → ℝ
  sw : Sm w
  sh : Sm h
  sf : Sm F

namespace Repair
variable (C : Repair E) {x : E}

def h₁ := X C.w C.h
def h₂ := X C.w C.h₁
def h₃ := X C.w C.h₂
def D := C.h^2+C.h₁^2+C.h₂^2+C.h₃^2
def r₃ := C.F*C.h₃/C.D
def r₂ := C.F*C.h₂/C.D - X C.w C.r₃
def r₁ := C.F*C.h₁/C.D - X C.w C.r₂
def r₀ := C.F*C.h/C.D - X C.w C.r₁
def ψ := C.h*C.r₁+C.h₁*C.r₂+C.h₂*C.r₃

theorem reg₁ : Sm C.h₁ := X_reg C.sw C.sh
theorem reg₂ : Sm C.h₂ := X_reg C.sw C.reg₁
theorem reg₃ : Sm C.h₃ := X_reg C.sw C.reg₂

theorem sd : Sm C.D :=
  (((C.sh.pow 2).add (C.reg₁.pow 2)).add (C.reg₂.pow 2)).add (C.reg₃.pow 2)

theorem count₃ : Frac C.D 1 C.r₃ := Frac.first (C.sf.mul C.reg₃) _
theorem count₂ : Frac C.D 2 C.r₂ :=
  ((Frac.first (C.sf.mul C.reg₂) _).promote C.sd).sub (C.count₃.dir C.sd C.sw)
theorem count₁ : Frac C.D 3 C.r₁ :=
  (((Frac.first (C.sf.mul C.reg₁) _).promote C.sd).promote C.sd).sub (C.count₂.dir C.sd C.sw)
theorem count₀ : Frac C.D 4 C.r₀ :=
  ((((Frac.first (C.sf.mul C.sh) _).promote C.sd).promote C.sd).promote C.sd).sub
    (C.count₁.dir C.sd C.sw)
theorem count : Frac C.D 3 C.ψ :=
  ((C.count₁.mul_left C.sh).add ((C.count₂.promote C.sd).mul_left C.reg₁)).add
    (((C.count₃.promote C.sd).promote C.sd).mul_left C.reg₂)

theorem transport (hx : C.D x ≠ 0) :
    X C.w C.ψ x = C.F x - C.h x * C.r₀ x := by
  have A := C.sh.differentiable (by simp) x
  have B := C.reg₁.differentiable (by simp) x
  have H := C.reg₂.differentiable (by simp) x
  have I := C.count₁.diff C.sd hx
  have J := C.count₂.diff C.sd hx
  have L := C.count₃.diff C.sd hx
  rw [ψ,X_add C.w ((A.mul I).add (B.mul J)) (H.mul L),
    X_add C.w (A.mul I) (B.mul J),X_mul C.w A I,X_mul C.w B J,X_mul C.w H L]
  have e : C.D x = C.h x ^ 2 + C.h₁ x ^ 2 + C.h₂ x ^ 2 + C.h₃ x ^ 2 := rfl
  rw [← show C.h₁ x = X C.w C.h x from rfl,
    ← show C.h₂ x = X C.w C.h₁ x from rfl,
    ← show C.h₃ x = X C.w C.h₂ x from rfl]
  have e₀ : C.r₀ x = C.F x*C.h x/C.D x - X C.w C.r₁ x := rfl
  have e₁ : C.r₁ x = C.F x*C.h₁ x/C.D x - X C.w C.r₂ x := rfl
  have e₂ : C.r₂ x = C.F x*C.h₂ x/C.D x - X C.w C.r₃ x := rfl
  have e₃ : C.r₃ x = C.F x*C.h₃ x/C.D x := rfl
  rw [e₀,e₁,e₂,e₃]
  field_simp
  linear_combination -C.F x * e

theorem zero_on (hF : EqOn C.F 0 K) (hK : IsOpen K) : EqOn C.ψ 0 K ∧ EqOn C.r₀ 0 K := by
  have H (a : E → ℝ) : EqOn (C.F * a / C.D) 0 K := fun x hx ↦ by
    simp only [Pi.div_apply,Pi.mul_apply,hF hx,Pi.zero_apply,zero_mul,zero_div]
  have S {a b : E → ℝ} (ha : EqOn a 0 K) (hb : EqOn b 0 K) :
      EqOn (a-X C.w b) 0 K := fun x hx ↦ by
    simp only [Pi.sub_apply,ha hx,X_zero_of_eqOn _ hb hK hx,Pi.zero_apply,sub_zero]
  have h₃ : EqOn C.r₃ 0 K := H _
  have h₂ : EqOn C.r₂ 0 K := S (H _) h₃
  have h₁ : EqOn C.r₁ 0 K := S (H _) h₂
  exact ⟨fun x hx ↦ by
    simp only [ψ,Pi.add_apply,Pi.mul_apply,h₁ hx,h₂ hx,h₃ hx,Pi.zero_apply,mul_zero,add_zero],
    S (H _) h₁⟩

end Repair

end Layer

end RobustWave
