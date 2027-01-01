module

public import Solution.LayerCorrect

/-! Smooth parameter families representing the radial coefficients and the cutoffs. The inverse scale need only be the actual reciprocal on the chosen physical parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞

structure Family (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dir : E
  L : Symbol
  A : E → ℝ
  B : E → ℝ
  pure : Set E
  ends : Ends A B pure
  ε : E → ℝ
  b : E → ℝ
  μ : E → ℝ
  inv : E → ℝ
  g₁ : E → ℝ
  m₁ : E → ℝ
  l₁ : E → ℝ
  se : ContDiff ℝ ∞ ε
  sb : ContDiff ℝ ∞ b
  sμ : ContDiff ℝ ∞ μ
  si : ContDiff ℝ ∞ inv
  sg₁ : ContDiff ℝ ∞ g₁
  sm₁ : ContDiff ℝ ∞ m₁
  sl₁ : ContDiff ℝ ∞ l₁
  et : δ dir ε = 0
  μt : δ dir μ = 0

namespace Family
variable (P : Family E) {z : Point E}

def g (x : E) := P.μ x * P.L.diag + P.ε x * P.g₁ x
def m (x : E) := P.μ x * P.L.cross + P.ε x * P.m₁ x
def l (x : E) := P.μ x * P.L.diag + P.ε x * P.l₁ x
def base (x : E) := P.b x ^ 2 - P.μ x * P.L.diag

theorem sg : Sm P.g := (P.sμ.mul contDiff_const).add (P.se.mul P.sg₁)
theorem sm : Sm P.m := (P.sμ.mul contDiff_const).add (P.se.mul P.sm₁)
theorem sl : Sm P.l := (P.sμ.mul contDiff_const).add (P.se.mul P.sl₁)

def J : Frame (Point E) where
  t := slow P.dir
  i := angX
  j := angY
  ε := lift P.ε
  b := lift P.b
  g := lift P.g
  m := lift P.m
  l := lift P.l
  se := lift_reg P.se
  sb := lift_reg P.sb
  sg := lift_reg P.sg
  sm := lift_reg P.sm
  sl := lift_reg P.sl
  et := by rw [δ_lift P.se,show (slow P.dir).1 = P.dir from rfl,P.et]; rfl
  ei := by rw [δ_lift P.se,show (angX (E := E)).1 = 0 from rfl,δ_zero]; rfl
  ej := by rw [δ_lift P.se,show (angY (E := E)).1 = 0 from rfl,δ_zero]; rfl

def R : Perturbation E where
  dir := P.dir
  second := P.inv * P.ε
  drift := P.inv * (fun _ ↦ -2) * P.b
  xx := P.inv * P.g₁
  xy := P.inv * (fun _ ↦ 2) * P.m₁
  yy := P.inv * P.l₁
  regSecond := P.si.mul P.se
  regDrift := (P.si.mul contDiff_const).mul P.sb
  regXX := P.si.mul P.sg₁
  regXY := (P.si.mul contDiff_const).mul P.sm₁
  regYY := P.si.mul P.sl₁

def H : Expansion P.L P.R P.A P.B P.ε P.pure 80 :=
  (Expansion.exists_order _ _ P.ends P.se P.et 80).some

def h := P.H.field
def F := (fun _ ↦ -(1:ℝ)/2) * lift P.μ * P.H.f
def v (z : Point E) := P.μ z.1 * P.H.v z - δ P.dir P.b z.1

theorem hs : Series ∅ 1 P.h := P.H.field_series P.ends P.se
theorem sh : Sm P.h := P.hs.reg
theorem sf : Sm P.F := (contDiff_const.mul (lift_reg P.sμ)).mul P.H.forcing.reg
theorem sv : Sm P.v := ((lift_reg P.sμ).mul P.H.potential.reg).sub (lift_reg (δ_reg P.sb _))

def C := P.J.repair P.sh P.sf
def wave := P.J.fixed P.C
def error (z : Point E) := P.v z + P.ε z.1 ^ 80 * P.J.price P.C z
def potential (z : Point E) := P.base z.1 + P.ε z.1 * P.error z

theorem pure_eq (hz : z.1 ∈ P.pure) : P.wave z = lead P.A P.B z := by
  have he : EqOn P.C.F 0 (Prod.fst ⁻¹' P.pure) := fun y hy ↦ by
    change P.F y = 0
    simp only [F,Pi.mul_apply,P.H.forcing.zero_on (show y.1 ∈ P.pure from hy),mul_zero]
  have hz' : P.C.ψ z = 0 := (P.C.zero_on he (P.ends.isOpen.preimage continuous_fst)).1 hz
  change Real.exp (P.ε z.1 ^ 81 * P.C.ψ z) * (lead P.A P.B z + P.ε z.1 * P.H.u z) = _
  rw [hz',P.H.wave.zero_on hz]
  simp

theorem periods (p q : ℤ) :
    Function.Periodic P.C.D (shift p q) ∧ Function.Periodic P.wave (shift p q) ∧
    Function.Periodic P.error (shift p q) := by
  have hf : Function.Periodic P.F (shift p q) :=
    ((show Function.Periodic (fun _ : Point E ↦ -(1:ℝ)/2) (shift p q) from fun _ ↦ rfl).mul
      (lift_period _ _ _)).mul (P.H.forcing.period _ _)
  have hp : Function.Periodic P.v (shift p q) :=
    ((lift_period _ _ _).mul (P.H.potential.period _ _)).sub (lift_period (δ P.dir P.b) p q)
  obtain ⟨hD,hw,hr⟩ := P.J.periods P.sh P.sf (lift_period _ _ _) (lift_period _ _ _)
    (lift_period P.g p q) (lift_period P.m p q) (lift_period P.l p q) (P.hs.period p q) hf
  refine ⟨hD,hw,fun z ↦ ?_⟩
  change Function.Periodic (P.J.price P.C) (shift p q) at hr
  simp only [error,hp z,hr z,Prod.fst_add,show (shift (E := E) p q).1 = 0 from rfl,add_zero]

end Family

end Layer

end RobustWave
