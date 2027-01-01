module

public import Solution.Homological

/-! The residual angular and radial operator on a layer. All coefficient variations are retained. A multiplier independent of the slow coordinate commutes with this operator. -/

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

structure Perturbation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dir : E
  second : E → ℝ
  drift : E → ℝ
  xx : E → ℝ
  xy : E → ℝ
  yy : E → ℝ
  regSecond : ContDiff ℝ ∞ second
  regDrift : ContDiff ℝ ∞ drift
  regXX : ContDiff ℝ ∞ xx
  regXY : ContDiff ℝ ∞ xy
  regYY : ContDiff ℝ ∞ yy

namespace Perturbation
variable (R : Perturbation E)

def op (f : Field E) :=
  lift R.second * δ₂ (slow R.dir) (slow R.dir) f +
  lift R.drift * δ (slow R.dir) f +
  lift R.xx * δ₂ angX angX f +
  lift R.xy * δ₂ angX angY f +
  lift R.yy * δ₂ angY angY f

theorem series {k : ℤ} (h : Series K k f) (ho : IsOpen K) : Series K k (R.op f) := by
  have hd := h.radial ho R.dir
  exact (((hd.radial ho R.dir).scale R.regSecond).add
    (hd.scale R.regDrift) |>.add
    ((h.angular (w := angX) (z := angX) rfl rfl).scale R.regXX) |>.add
    ((h.angular (w := angX) (z := angY) rfl rfl).scale R.regXY)).add
    ((h.angular (w := angY) (z := angY) rfl rfl).scale R.regYY)

theorem op_add (hf : Sm f) (hg : Sm g) : R.op (f+g) = R.op f + R.op g := by
  unfold op
  simp only [δ₂_add hf hg,δ_add hf hg]
  ring

theorem slow_scale (ha : Sm a) (hf : Sm f) (he : δ R.dir a = 0) :
    δ (slow R.dir) (lift a * f) = lift a * δ (slow R.dir) f := by
  rw [δ_mul (lift_reg ha) hf,δ_lift ha,show (slow R.dir).1 = R.dir by rfl,he,
    show lift (0:E → ℝ) = 0 from rfl,mul_zero,add_zero]

theorem op_scale (ha : Sm a) (hf : Sm f) (he : δ R.dir a = 0) :
    R.op (lift a * f) = lift a * R.op f := by
  unfold op δ₂
  have h₁ : (angX (E := E)).1 = 0 := rfl
  have h₂ : (angY (E := E)).1 = 0 := rfl
  rw [R.slow_scale ha hf he,R.slow_scale ha (δ_reg hf _) he,
    δ_lift_mul ha hf h₁,δ_lift_mul ha (δ_reg hf _) h₁,
    δ_lift_mul ha hf h₂,δ_lift_mul ha (δ_reg hf _) h₁,δ_lift_mul ha (δ_reg hf _) h₂]
  ring

def term (a : E → ℝ) (p q : ℤ) : E → ℝ := fun x ↦
  R.second x * δ₂ R.dir R.dir a x + R.drift x * δ R.dir a x -
    (R.xx x * p^2 + R.xy x * p * q + R.yy x * q^2) * a x

theorem term_reg (ha : Sm a) (p q : ℤ) : Sm (R.term a p q) :=
  ((R.regSecond.mul (δ₂_reg ha _ _)).add (R.regDrift.mul (δ_reg ha _))).sub
    ((((R.regXX.mul contDiff_const).add ((R.regXY.mul contDiff_const).mul contDiff_const)).add
      (R.regYY.mul contDiff_const)).mul ha)

theorem op_atom (ha : Sm a) (p q : ℤ) :
    R.op (atom a p q) = atom (R.term a p q) p q := by
  have h₁ : (angX (E := E)).1 = 0 := rfl
  have h₂ : (angY (E := E)).1 = 0 := rfl
  unfold op
  rw [show δ₂ (slow R.dir) (slow R.dir) (atom a p q) =
      δ (slow R.dir) (δ (slow R.dir) (atom a p q)) from rfl,
    δ_slow_atom ha,δ_slow_atom (δ_reg ha _),δ₂_atom ha _ _ h₁ h₁,
    δ₂_atom ha _ _ h₁ h₂,δ₂_atom ha _ _ h₂ h₂]
  ext x
  simp only [atom,lift,term,δ₂,Pi.mul_apply,Pi.add_apply,angX,angY,arg]
  ring

theorem term_zero (he : EqOn a 0 K) (ho : IsOpen K) (p q : ℤ) :
    EqOn (R.term a p q) 0 K := by
  have hd := δ_eqOn_zero he ho R.dir
  intro x hx
  simp [term,δ₂,hd hx,he hx,δ_eqOn_zero hd ho R.dir hx]

end Perturbation

end Layer

end RobustWave
