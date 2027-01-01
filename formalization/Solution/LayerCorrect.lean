module

public import Solution.LayerFrame

/-! Exact cancellation of a smooth high-order error with a real exponential multiplier. No sign condition or division by the wave is required. -/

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
namespace Frame
variable (J : Frame E) {x : E} {h F φ : E → ℝ}

theorem op_scaled (hφ : ContDiffAt ℝ ∞ φ x) (hh : ContDiffAt ℝ ∞ h x) (n : ℕ) :
    J.op (twist (J.ε^n * φ) h) x = Real.exp (J.ε x ^ n * φ x) *
      (J.op h x + J.ε x ^ n * (2 * X (J.vec h) φ x +
        h x * (J.principal φ x + J.ε x ^ n * J.form φ x))) := by
  have ht := δ_pow_zero J.se J.et n
  have hi := δ_pow_zero J.se J.ei n
  have hj := δ_pow_zero J.se J.ej n
  have he : Sm (J.ε^n) := J.se.pow _
  rw [J.op_twist (φ := J.ε^n * φ) (he.contDiffAt.mul hφ) hh]
  simp only [principal,form,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,X_vec,
    δ₂_scaleAt he hφ ht ht,δ₂_scaleAt he hφ hi hi,δ₂_scaleAt he hφ hi hj,
    δ₂_scaleAt he hφ hj hj,δ_scaleAt he hφ ht,δ_scaleAt he hφ hi,δ_scaleAt he hφ hj]
  ring

def repair (hh : Sm h) (hf : Sm F) : Repair E := ⟨J.vec h,h,F,J.svec hh,hh,hf⟩

def price (C : Repair E) : E → ℝ :=
  J.principal C.ψ + J.ε^81 * J.form C.ψ - (fun _ ↦ (2:ℝ)) * C.r₀

def fixed (C : Repair E) : E → ℝ := twist (J.ε^81 * C.ψ) C.h

theorem fixed_reg (C : Repair E) (hx : C.D x ≠ 0) :
    ContDiffAt ℝ ∞ (J.fixed C) x :=
  (((J.se.pow 81).contDiffAt.mul (C.count.regAt C.sd hx)).exp).mul C.sh.contDiffAt

theorem exact_eq (hh : Sm h) (hf : Sm F) (hx : (J.repair hh hf).D x ≠ 0)
    {V : ℝ} (herr : J.op h x = V * h x - J.ε x ^ 81 * (2 * F x)) :
    J.op (J.fixed (J.repair hh hf)) x =
      (V + J.ε x ^ 81 * J.price (J.repair hh hf) x) * J.fixed (J.repair hh hf) x := by
  let C := J.repair hh hf
  have ht : X (J.vec h) C.ψ x = F x - h x * C.r₀ x := C.transport hx
  change J.op (twist (J.ε^81 * C.ψ) h) x =
    (V + J.ε x ^ 81 * J.price C x) * (Real.exp (J.ε x^81*C.ψ x) * h x)
  rw [J.op_scaled (C.count.regAt C.sd hx) hh.contDiffAt,ht,herr]
  simp only [price,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  ring

theorem price_count (C : Repair E) : Frac C.D 8 (J.price C) := by
  have d (v : E) : Frac C.D 4 (δ v C.ψ) := C.count.partial_dir C.sd v
  have e (u v : E) : Frac C.D 5 (δ₂ u v C.ψ) := (d v).partial_dir C.sd u
  have c : Sm (fun _ : E ↦ (2:ℝ)) := contDiff_const
  have ee : Sm (J.ε^2) := J.se.pow _
  have A : Frac C.D 5 (J.principal C.ψ) :=
    ((((e _ _).mul_left ee).add ((e _ _).mul_left J.sg)).add
      ((e _ _).mul_left (c.mul J.sm))).add ((e _ _).mul_left J.sl)
  have B : Frac C.D 8 (J.form C.ψ) := by
    unfold form
    simp only [sq (δ _ C.ψ)]
    exact ((((d _ |>.mul (d _)).mul_left ee).add (((d _).mul (d _)).mul_left J.sg)).add
      (((d _).mul_left (c.mul J.sm)).mul (d _))).add (((d _).mul (d _)).mul_left J.sl)
  exact ((A.raise C.sd (by decide)).add (B.mul_left (J.se.pow _))).sub
    ((C.count₀.mul_left c).raise C.sd (by decide))

theorem periods (hh : Sm h) (hf : Sm F) (he : Function.Periodic J.ε u)
    (hb : Function.Periodic J.b u) (hg : Function.Periodic J.g u)
    (hm : Function.Periodic J.m u) (hl : Function.Periodic J.l u)
    (hp : Function.Periodic h u) (hq : Function.Periodic F u) :
    let C := J.repair hh hf
    Function.Periodic C.D u ∧ Function.Periodic (J.fixed C) u ∧
      Function.Periodic (J.price C) u := by
  let C := J.repair hh hf
  obtain ⟨hD,hψ,hr⟩ := C.period (J.vec_period h he hb hg hm hl hp) hp hq
  have df (v : E) := δ_period hψ v
  have dd (v w : E) : Function.Periodic (δ₂ v w C.ψ) u := δ_period (df w) v
  have hc : Function.Periodic C.h u := hp
  change Function.Periodic C.D u ∧ Function.Periodic (J.fixed C) u ∧
    Function.Periodic (J.price C) u
  refine ⟨hD,fun x ↦ ?_,fun x ↦ ?_⟩
  · simp only [fixed,twist,Pi.mul_apply,Pi.pow_apply,he x,hψ x,hc x]
  · simp only [price,principal,form,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,
      he x,hg x,hm x,hl x,df _ x,dd _ _ x,hr x]

end Frame

end Layer

end RobustWave
