module

public import Solution.Statement

/-! The elementary real Fourier algebra in Appendix C. Both components of a frequency may have either sign, including pure harmonics. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

abbrev Point (E : Type*) := E × ℝ × ℝ
abbrev Field (E : Type*) := Point E → ℝ

def lift (A : E → ℝ) : Field E := fun z ↦ A z.1
def arg (p q : ℤ) : Field E := fun z ↦ p*z.2.1 + q*z.2.2
def mode (p q : ℤ) : Field E := fun z ↦ Real.cos (arg p q z)
def lead (A B : E → ℝ) : Field E := lift A * mode 1 0 + lift B * mode 0 1

theorem mode_neg (p q : ℤ) : mode (E := E) (-p) (-q) = mode p q := by
  ext z
  simp only [mode,arg,Int.cast_neg,neg_mul,← neg_add,Real.cos_neg]

@[simp] theorem mode_zero : mode (E := E) 0 0 = 1 := by
  ext z; simp [mode,arg]

theorem mode_mul (p q r s : ℤ) :
    (2:Field E)*mode p q * mode r s =
      mode (p-r) (q-s) + mode (p+r) (q+s) := by
  ext z
  simp only [mode,arg,Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply,Real.two_mul_cos_mul_cos,
    Int.cast_add,Int.cast_sub]
  congr 2 <;> ring

theorem lead_mode (A B : E → ℝ) (p q : ℤ) :
    lead A B * ((2:Field E)*mode p q) =
      lift A * (mode (p-1) q + mode (p+1) q) +
      lift B * (mode p (q-1) + mode p (q+1)) := by
  rw [lead,add_mul,mul_assoc,mul_comm (mode 1 0),mode_mul,mul_assoc (lift B),
    mul_comm (mode 0 1),mode_mul,add_zero,sub_zero,sub_zero,add_zero]

def swap (w : Field E) : Field E := fun z ↦ w (z.1,z.2.2,z.2.1)
@[simp] theorem swap_add (f g : Field E) : swap (f+g) = swap f + swap g := rfl
@[simp] theorem swap_mul (f g : Field E) : swap (f*g) = swap f * swap g := rfl
@[simp] theorem swap_neg (f : Field E) : swap (-f) = -swap f := rfl
@[simp] theorem swap_lift (A : E → ℝ) : swap (lift A) = lift A := rfl
@[simp] theorem swap_mode (p q : ℤ) : swap (E := E) (mode p q) = mode q p := by
  ext z; simp [swap,mode,arg,add_comm]
@[simp] theorem swap_lead (A B : E → ℝ) : swap (lead A B) = lead B A := by
  simp [lead,add_comm]

/-- Angular synthesis using multiplication by the two-mode wave, or a mode
whose two indices are nonzero. Coefficient dependence is polynomial in A,B. -/
inductive Synth (A B : E → ℝ) : Field E → Prop
  | mixed (p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) (ha : Odd (p+q)) : Synth A B (mode p q)
  | prod (p q : ℤ) (ha : Even (p+q)) : Synth A B (lead A B * mode p q)
  | add {f g : Field E} : Synth A B f → Synth A B g → Synth A B (f+g)
  | neg {f : Field E} : Synth A B f → Synth A B (-f)
  | left {f : Field E} : Synth A B f → Synth A B (lift A * f)
  | right {f : Field E} : Synth A B f → Synth A B (lift B * f)

end Layer

end RobustWave
