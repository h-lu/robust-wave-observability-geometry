module

public import Solution.Twist

/-! Three scaled directions, the normalized wave operator with radial drift, and the gradient vector field of Appendix C. -/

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

structure Frame (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  t : E
  i : E
  j : E
  ε : E → ℝ
  b : E → ℝ
  g : E → ℝ
  m : E → ℝ
  l : E → ℝ
  se : ContDiff ℝ ∞ ε
  sb : ContDiff ℝ ∞ b
  sg : ContDiff ℝ ∞ g
  sm : ContDiff ℝ ∞ m
  sl : ContDiff ℝ ∞ l
  et : δ t ε = 0
  ei : δ i ε = 0
  ej : δ j ε = 0

namespace Frame
variable (J : Frame E) {x : E} {h F φ : E → ℝ}

def principal (h : E → ℝ) := J.ε^2 * δ₂ J.t J.t h + J.g * δ₂ J.i J.i h +
  (fun _ ↦ (2:ℝ))*J.m * δ₂ J.i J.j h + J.l * δ₂ J.j J.j h

def form (h : E → ℝ) := J.ε^2 * δ J.t h^2 + J.g * δ J.i h^2 +
  (fun _ ↦ (2:ℝ))*J.m * δ J.i h * δ J.j h + J.l * δ J.j h^2

def op (h : E → ℝ) := J.principal h - (fun _ ↦ (2:ℝ))*J.ε*J.b*δ J.t h +
  (J.b^2 - J.ε * δ J.t J.b) * h

def v₀ (h : E → ℝ) := J.ε * δ J.t h - J.b*h
def v₁ (h : E → ℝ) := J.g * δ J.i h + J.m * δ J.j h
def v₂ (h : E → ℝ) := J.m * δ J.i h + J.l * δ J.j h

def vec (h : E → ℝ) (x : E) : E :=
  (J.ε x * J.v₀ h x) • J.t + J.v₁ h x • J.i + J.v₂ h x • J.j

theorem sv₀ (hh : Sm h) : Sm (J.v₀ h) := (J.se.mul (δ_reg hh _)).sub (J.sb.mul hh)
theorem sv₁ (hh : Sm h) : Sm (J.v₁ h) := (J.sg.mul (δ_reg hh _)).add (J.sm.mul (δ_reg hh _))
theorem sv₂ (hh : Sm h) : Sm (J.v₂ h) := (J.sm.mul (δ_reg hh _)).add (J.sl.mul (δ_reg hh _))

theorem svec (hh : Sm h) : Sm (J.vec h) :=
  (((J.se.mul (J.sv₀ hh)).smul contDiff_const).add
    ((J.sv₁ hh).smul contDiff_const)).add ((J.sv₂ hh).smul contDiff_const)

theorem X_vec (h φ : E → ℝ) (x : E) :
    X (J.vec h) φ x = J.ε x * J.v₀ h x * δ J.t φ x + J.v₁ h x * δ J.i φ x +
      J.v₂ h x * δ J.j φ x := by
  simp only [X,δ,vec,map_add,map_smul,smul_eq_mul]

theorem vec_period (h : E → ℝ) (he : Function.Periodic J.ε u) (hb : Function.Periodic J.b u)
    (hg : Function.Periodic J.g u) (hm : Function.Periodic J.m u) (hl : Function.Periodic J.l u)
    (hh : Function.Periodic h u) :
    Function.Periodic (J.vec h) u := by
  intro x
  simp only [vec,v₀,v₁,v₂,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,he x,hb x,hg x,hm x,hl x,
    hh x,δ_period hh _ x]

set_option maxHeartbeats 600000 in
theorem op_twist (hφ : ContDiffAt ℝ ∞ φ x) (hh : ContDiffAt ℝ ∞ h x) :
    J.op (twist φ h) x = Real.exp (φ x) *
     (J.op h x + 2 * X (J.vec h) φ x + h x * (J.principal φ x + J.form φ x)) := by
  simp only [op,principal,form,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,
    δ₂_twist hφ hh,δ_twist (hφ.differentiableAt (by simp)) (hh.differentiableAt (by simp)),
    X_vec,v₀,v₁,v₂]
  rw [show twist φ h x = Real.exp (φ x) * h x from rfl]
  ring

end Frame

end Layer

end RobustWave
