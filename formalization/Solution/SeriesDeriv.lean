module

public import Solution.TrigSeries

/-! Closure of the finite real series under the radial derivatives and angular pairings appearing in the normalized wave operator. -/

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

variable {k : ℤ} {w z : Point E}

def δ₂ (w z : E) (a : E → ℝ) := δ w (δ z a)

theorem δ₂_reg (ha : Sm a) (w z : E) : Sm (δ₂ w z a) := δ_reg (δ_reg ha _) _

theorem δ₂_add (ha : Sm a) (hb : Sm b) (w z : E) :
    δ₂ w z (a+b) = δ₂ w z a + δ₂ w z b := by
  rw [δ₂,δ_add ha hb,δ_add (δ_reg ha _) (δ_reg hb _)]; rfl

theorem δ_lift_mul (ha : Sm a) (hf : Sm f) (hw : w.1 = 0) :
    δ w (lift a * f) = lift a * δ w f := by
  rw [δ_mul (lift_reg ha) hf,δ_lift ha,hw,δ_zero,show lift (0:E → ℝ) = 0 from rfl,mul_zero,add_zero]

theorem δ₂_lift_mul (ha : Sm a) (hf : Sm f) (hw : w.1 = 0) (hz : z.1 = 0) :
    δ₂ w z (lift a * f) = lift a * δ₂ w z f := by
  rw [δ₂,δ_lift_mul ha hf hz,δ_lift_mul ha (δ_reg hf _) hw]; rfl

theorem δ_slow_atom (ha : Sm a) (v : E) (p q : ℤ) :
    δ (slow v) (atom a p q) = atom (δ v a) p q := by
  rw [atom,δ_mul (lift_reg ha) (mode_reg p q),δ_mode,δ_lift ha]
  ext x
  simp [slow,arg,atom,lift,mul_comm]

theorem δ₂_mode (p q : ℤ) (w z : Point E) :
    δ₂ w z (mode p q) = (fun _ ↦ -(arg p q z*arg p q w)) * mode p q := by
  rw [δ₂,δ_mode,δ_const_mul (sine_reg _ _),δ_sine]
  ext x
  simp [mul_assoc]

theorem δ₂_atom (ha : Sm a) (p q : ℤ) (hw : w.1 = 0) (hz : z.1 = 0) :
    δ₂ w z (atom a p q) = atom (fun x ↦ a x * -(arg p q z*arg p q w)) p q := by
  rw [atom,δ₂_lift_mul ha (mode_reg _ _) hw hz,δ₂_mode,← mul_assoc]
  rfl

namespace Series
theorem radial (h : Series K k f) (ho : IsOpen K) (v : E) :
    Series K k (δ (slow v) f) := by
  induction h with
  | term p q he ha hz => rw [δ_slow_atom ha]; exact .term _ _ he (δ_reg ha _) (δ_eqOn_zero hz ho v)
  | add h g hi hj => rw [δ_add h.reg g.reg]; exact hi.add hj

theorem angular (h : Series K k f) (hw : w.1 = 0) (hz : z.1 = 0) :
    Series K k (δ₂ w z f) := by
  induction h with
  | term p q he ha h₀ =>
    rw [δ₂_atom ha p q hw hz]
    exact .term _ _ he (ha.mul contDiff_const) (fun _ hx ↦ by simp only [h₀ hx,Pi.zero_apply,zero_mul])
  | add h g hi hj => rw [δ₂_add h.reg g.reg]; exact hi.add hj
end Series

end Layer

end RobustWave
