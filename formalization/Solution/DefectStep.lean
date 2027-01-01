module

public import Solution.SplitRates

/-! One finite normal correction raises the order of the residual and uses only smooth operations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Lorentz.Repair

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
variable {b t s : ℝ} {z : ℝ × X} {U V : ℝ × X → ℝ} {W : ℝ × X → E}

variable {w u' v : ℝ × X → ℝ}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable {f h l c e k u₀ : ℝ × X → ℝ}

local notation "Loc" m:max b:max c:max => Local (d := m) b c
variable [T2Space X]

variable {ι : Type*} {R : Scale ι} {W : Weight R}
  {e₁ e₂ e₃ : ℤ} {c₁ c₂ : Bool} {m n₀ : ℕ}
variable {F H U₀ A₀ V₀ C D R₀ D₀ E₀ W₀ : Family ι X}

variable {T : Track d X W}


theorem Local.power_form (hr : Loc d r z) (B : Body d X) (f : ℝ × X → ℝ) (m : ℕ) :
    G B (r^(m+1)) f z = (m+1:ℝ) * r z^m * G B r f z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ r (m+1),(hr.pow _).mul_form hr,ih]
    simp only [Pi.pow_apply,Nat.cast_succ,pow_succ]
    ring

theorem Local.power_box (hr : Loc d r z) (B : Body d X) (m : ℕ) :
    box B (r^(m+2)) z = (m+2:ℝ) * r z^(m+1) * box B r z +
      (m+2:ℝ) * (m+1:ℝ) * r z^m * Q B r z := by
  induction m with
  | zero =>
    rw [zero_add, sq,hr.mul_wave hr]
    simp only [Q, Nat.cast_zero,pow_one,pow_zero,zero_add]
    ring
  | succ m ih =>
    rw [show m.succ + 2 = (m+2)+1 by omega,pow_succ r (m+2),(hr.pow _).mul_wave hr,ih,
      hr.power_form B r (m+1)]
    simp only [Pi.pow_apply,Nat.cast_succ,Q,pow_succ]
    ring

section
variable (B : Body d X) (r ψ V : ℝ × X → ℝ) (m : ℕ) (w e c : ℝ × X → ℝ)

def pad := (-(1:ℝ)/((m+2:ℝ)*(m+1:ℝ))) • (ψ*e)
def remain := r * defect B c V + (m+2:ℝ) • (box B r * c) +
  (2*(m+2:ℝ)) • G B r c
def replaceField := w + r^(m+1) * pad ψ m e
def replaceDefect := r * ψ * e + remain B r V m (pad ψ m e)
end

theorem defect_move (hr : Loc d r z) (hw : Loc d w z) (hc : Loc d c z) (m : ℕ)
    (B : Body d X) (V : ℝ × X → ℝ) :
    defect B (r*(w+r^(m+1)*c)) V z = defect B (r*w) V z +
      (m+2:ℝ)*(m+1:ℝ)*r z^m * Q B r z * c z + r z^(m+1) * remain B r V m c z := by
  rw [mul_add,← mul_assoc,← pow_succ']
  unfold remain defect
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  rw [(hr.mul hw).add_wave ((hr.pow _).mul hc),(hr.pow _).mul_wave hc,hr.power_box B m,
    hr.power_form B c (m+1)]
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem step_eq (hr : Loc d r z) (hw : Loc d w z) (hψ : Loc d ψ z) (he : Loc d e z)
    (hu : (Q B r z + r z^2) * ψ z = 1) (h : defect B (r*w) V z = r z^m * e z) :
    defect B (r*replaceField r ψ m w e) V z = r z^(m+1) * replaceDefect B r ψ V m e z := by
  have hc : Loc d (pad ψ m e) z := (hψ.mul he).smul _
  rw [replaceField,defect_move hr hw hc m,h]
  simp only [pad,replaceDefect,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  have h₁ : (m+1:ℝ) ≠ 0 := by positivity
  have h₂ : (m+2:ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  linear_combination -r z^m * e z * hu

end Lorentz.Repair

end RobustWave
