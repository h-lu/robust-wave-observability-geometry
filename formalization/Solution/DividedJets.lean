module

public import Solution.RepairMatrix
public import Solution.RepairSupport

/-! Triangular transformation of all four generators under multiplication by a wall defining function. -/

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


section
variable (B : Body d X) (r w : ℝ × X → ℝ)

def q₁ := (2:ℝ) • (r * G B r w) + w * Q B r
def s₂ := r * (q₁ B r w + (2:ℝ) • (r * G B r w))
def s₁ := r * G B (q₁ B r w) w + G B (Q B (r*w)) r
def z₃ := (2:ℝ) • (r^2 * q₁ B r w)
def z₂ := r^2 * ((2:ℝ) • (r * G B r (Q B w))) +
  q₁ B r w * (q₁ B r w + (2:ℝ) • (r * G B r w)) + (2:ℝ) • (r * G B r (Q B (r*w)))
def z₁ := r^2 * G B (q₁ B r w) (Q B w) +
  q₁ B r w * G B (q₁ B r w) w + G B (q₁ B r w) (Q B (r*w))
end

theorem multiply_Q (hr : Loc d r z) (hw : Loc d w z) (B : Body d X) :
    Q B (r*w) z = r z^2 * Q B w z + w z * q₁ B r w z := by
  unfold q₁ Q
  rw [hr.mul_form hw,G_symm B w (r*w),hr.mul_form hw,G_symm B r (r*w),hr.mul_form hw,
    G_symm B w r]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

theorem Local.q₁ (hr : Loc d r z) (hw : Loc d w z) (hB : Admissible B) :
    Loc d (Repair.q₁ B r w) z :=
  ((hr.mul (hr.form hw hB)).smul 2).add (hw.mul (hr.quad hB))

theorem multiply_dQ (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z) (f : ℝ × X → ℝ) :
    G B (Q B (r*w)) f z = r z^2 * G B (Q B w) f z + q₁ B r w z * G B w f z +
      2 * r z * Q B w z * G B r f z + w z * G B (q₁ B r w) f z := by
  have he : Q B (r*w) =ᶠ[𝓝 z] (r*r) * Q B w + w * q₁ B r w := by
    filter_upwards [hr.eventually_nhds,hw.eventually_nhds] with y hy ht
    simpa only [Pi.add_apply,Pi.mul_apply,sq] using multiply_Q hy ht B
  have hq := hw.quad hB
  have ha := hr.q₁ hw hB
  rw [G_germ_left B he,((hr.mul hr).mul hq).add_form (hw.mul ha),
    (hr.mul hr).mul_form hq,hr.mul_form hr,hw.mul_form ha]
  simp only [Pi.mul_apply]
  ring

theorem multiply_S (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z) :
    S B (r*w) z = r z^3 * S B w z + s₂ B r w z * Q B w z + s₁ B r w z * w z := by
  unfold S s₂ s₁
  rw [hr.mul_form hw,G_symm B w (Q B (r*w)),multiply_dQ hB hr hw,
    G_symm B r (Q B (r*w)),G_symm B (Q B w) w]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Q]
  ring

theorem multiply_Z (hB : Admissible B) (hr : Loc d r z) (hw : Loc d w z) :
    Z B (r*w) z = r z^4 * Z B w z + z₃ B r w z * S B w z +
      z₂ B r w z * Q B w z + z₁ B r w z * w z := by
  unfold Z z₃ z₂ z₁ S
  rw [multiply_dQ hB hr hw,G_symm B (Q B w) (Q B (r*w)),multiply_dQ hB hr hw,
    G_symm B w (Q B (r*w)),multiply_dQ hB hr hw,G_symm B (Q B w) w]
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,smul_eq_mul,Q]
  ring

end Lorentz.Repair

end RobustWave
