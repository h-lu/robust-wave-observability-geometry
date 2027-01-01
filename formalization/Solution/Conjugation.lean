module

public import Solution.LorentzProduct

/-! Conjugation for a smooth real weight. The zeroth-order term with the wave operator on the weight is retained as a lower-order error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w v : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

def e (s r : ℝ) := Real.exp (s*r)
def conj (s : ℝ) (φ g : ℝ × X → ℝ) := (e s ∘ φ) * g

def S (B : Body d X) (s : ℝ) (φ a : ℝ × X → ℝ) (z : ℝ × X) :=
  box B a z + s^2 * G B φ φ z * a z

def T (B : Body d X) (s : ℝ) (φ a : ℝ × X → ℝ) (z : ℝ × X) :=
  -2 * s * G B φ a z

theorem e_reg (s : ℝ) : ContDiff ℝ ∞ (e s) :=
  by unfold e; fun_prop

theorem e_deriv (s r : ℝ) : deriv (e s) r = e s r * s :=
  ((hasDerivAt_id' r).const_mul s).exp.deriv.trans (by rw [mul_one]; rfl)

theorem e_second (s r : ℝ) : deriv (deriv (e s)) r = e s r * s^2 := by
  have h : deriv (e s) = fun r ↦ e s r * s := funext (e_deriv s)
  rw [h,deriv_mul_const ((e_reg s).differentiable (by simp) r),e_deriv]
  ring

theorem e_cancel (s r : ℝ) : e s r * e (-s) r = 1 := by
  rw [e,e,← Real.exp_add]
  ring_nf
  rw [Real.exp_zero]

omit [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem conj_reg (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) : Reg d (conj s φ a) :=
  ((e_reg s).contMDiff.comp hφ).mul ha

omit [MeasurableSpace X] [TopologicalSpace X] [IsManifold (Iₑ d) ∞ X] in
@[simp] theorem conj_apply (φ a : ℝ × X → ℝ) (s : ℝ) (z : ℝ × X) :
    conj s φ a z = e s (φ z) * a z := rfl

omit [MeasurableSpace X] [TopologicalSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem conj_neg (φ a : ℝ × X → ℝ) (s : ℝ) : conj (-s) φ (conj s φ a) = a := by
  funext z
  rw [conj_apply,conj_apply,← mul_assoc,mul_comm _ (e s _),e_cancel,one_mul]

theorem box_conj (B : Body d X) (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) (z : ℝ × X) :
    box B (conj (-s) φ a) z = e (-s) (φ z) *
      (S B s φ a z + T B s φ a z - s * box B φ z * a z) := by
  rw [conj,box_mul B ((e_reg (-s)).contMDiff.comp hφ) ha,
    box_post B hφ (e_reg (-s)),G_post B hφ (e_reg (-s)),e_second,e_deriv,Function.comp_apply,S,T]
  ring

theorem conjugate (B : Body d X) (hφ : Reg d φ) (hg : Reg d g) (s : ℝ) (z : ℝ × X) :
    let a := conj s φ g
    S B s φ a z + T B s φ a z =
      e s (φ z) * box B g z + s * box B φ z * a z := by
  have h := box_conj B hφ (conj_reg hφ hg s) s z
  rw [conj_neg] at h
  dsimp only
  rw [h,← mul_assoc (e s _) (e (-s) _),e_cancel,one_mul,sub_add_cancel]

theorem trace_conj (B : Body d X) (hφ : Reg d φ) (hg : Reg d g)
    (s : ℝ) (hz : g z = 0) :
    traceD B (conj s φ g) z = e s (φ z) * traceD B g z := by
  rw [conj,trace_mul B ((e_reg s).contMDiff.comp hφ) hg,hz,zero_mul,add_zero]
  rfl

end Lorentz

end RobustWave
