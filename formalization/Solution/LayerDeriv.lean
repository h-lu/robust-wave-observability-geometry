module

public import Solution.Synthesis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Directional calculus for the slow coordinate and the two angles, with all geometric parameters retained as smooth variables. -/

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

def δ (v : E) (a : E → ℝ) (x : E) := fderiv ℝ a x v

theorem δ_reg (ha : Sm a) (v : E) : Sm (δ v a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem δ_add (ha : Sm a) (hb : Sm b) (v : E) : δ v (a+b) = δ v a + δ v b := by
  ext x
  simp only [δ,Pi.add_apply,fderiv_add (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x),add_apply]

theorem δ_mul (ha : Sm a) (hb : Sm b) (v : E) : δ v (a*b) = a*δ v b + b*δ v a := by
  ext x
  simp only [δ,Pi.add_apply,Pi.mul_apply,fderiv_mul (ha.differentiable (by simp) x)
    (hb.differentiable (by simp) x),add_apply,
    smul_apply,smul_eq_mul]

@[simp] theorem δ_neg (a : E → ℝ) (v : E) : δ v (-a) = -δ v a := by ext; simp [δ,fderiv_neg]
@[simp] theorem δ_zero (a : E → ℝ) : δ 0 a = 0 := by ext; simp [δ]
@[simp] theorem δ_const (c : ℝ) (v : E) : δ v (fun _ ↦ c) = 0 := by ext; simp [δ]

theorem δ_const_mul (ha : Sm a) (v : E) (c : ℝ) :
    δ v ((fun _ ↦ c)*a) = (fun _ ↦ c)*δ v a := by
  rw [δ_mul contDiff_const ha,δ_const,mul_zero,add_zero]

theorem δ_eqOn_zero (h : EqOn a 0 K) (ho : IsOpen K) (v : E) :
    EqOn (δ v a) 0 K := by
  intro x hx
  have he : a =ᶠ[𝓝 x] 0 := (ho.eventually_mem hx).mono fun _ hy ↦ h hy
  simp [δ,he.fderiv_eq]

theorem lift_reg (ha : Sm a) : Sm (lift a) := ha.comp contDiff_fst

theorem δ_lift (ha : Sm a) (w : Point E) : δ w (lift a) = lift (δ w.1 a) := by
  ext x
  change fderiv ℝ (a ∘ Prod.fst) x w = _
  rw [fderiv_comp _ (ha.differentiable (by simp) _) differentiableAt_fst,fderiv_fst]
  rfl

def angX : Point E := (0,1,0)
def angY : Point E := (0,0,1)
def slow (v : E) : Point E := (v,0,0)

def sine (p q : ℤ) : Field E := fun z ↦ Real.sin (arg p q z)

theorem arg_reg (p q : ℤ) : Sm (arg (E := E) p q) := by unfold arg; fun_prop
theorem mode_reg (p q : ℤ) : Sm (mode (E := E) p q) := Real.contDiff_cos.comp (arg_reg p q)
theorem sine_reg (p q : ℤ) : Sm (sine (E := E) p q) := Real.contDiff_sin.comp (arg_reg p q)

theorem δ_arg (p q : ℤ) (w : Point E) (x : Point E) :
    δ w (arg p q) x = arg p q w := by
  let L := ContinuousLinearMap.snd ℝ E (ℝ × ℝ)
  let F := ((p : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (q : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp L
  exact congrArg (fun g : Point E →L[ℝ] ℝ ↦ g w) (F.hasFDerivAt (x := x)).fderiv

theorem δ_mode (p q : ℤ) (w : Point E) :
    δ w (mode p q) = (fun _ ↦ -arg p q w) * sine p q := by
  ext x
  have h := (arg_reg (E := E) p q).differentiable (by simp) x
  change fderiv ℝ (Real.cos ∘ arg p q) x w = _
  rw [((Real.hasDerivAt_cos _).comp_hasFDerivAt x h.hasFDerivAt).fderiv,
    smul_apply,smul_eq_mul,show fderiv ℝ (arg p q) x w = _ from δ_arg p q w x]
  simp [sine,mul_comm]

theorem δ_sine (p q : ℤ) (w : Point E) :
    δ w (sine p q) = (fun _ ↦ arg p q w) * mode p q := by
  ext x
  have h := (arg_reg (E := E) p q).differentiable (by simp) x
  change fderiv ℝ (Real.sin ∘ arg p q) x w = _
  rw [((Real.hasDerivAt_sin _).comp_hasFDerivAt x h.hasFDerivAt).fderiv,
    smul_apply,smul_eq_mul,show fderiv ℝ (arg p q) x w = _ from δ_arg p q w x]
  simp [mode,mul_comm]

end Layer

end RobustWave
