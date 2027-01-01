module

public import Solution.Conjugation

/-! The positive space-time squared gradient under multiplication and exponential conjugation. The estimates are independent of the number of components. -/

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

theorem twice_cross {u v a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b) :
    2*u*v*c ≤ u^2*a + v^2*b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [sq_nonneg (u^2*a - v^2*b),mul_le_mul_of_nonneg_left hc (sq_nonneg (2*u*v))]

theorem dot_mul (B : Body d X) (ha : Reg d a) (hg : Reg d g) (r : ℝ × X → ℝ) (z : ℝ × X) :
    dot B (a*g) r z = a z * dot B g r z + g z * dot B a r z :=
  gradDot_mul B (space_reg ha z.1) (space_reg hg z.1) (fun x ↦ r (z.1,x)) z.2

theorem power_mul (B : Body d X) (ha : Reg d a) (hg : Reg d g) (z : ℝ × X) :
    power B (a*g) z ≤ 2*(a z ^ 2 * power B g z + g z ^ 2 * power B a z) := by
  have h₁ : 2*a z*g z*dot B g a z ≤ a z^2*dot B g g z + g z^2*dot B a a z :=
    twice_cross (gradDot_self_nonneg _ _ _) (gradDot_self_nonneg _ _ _)
      (gradDot_cs B (fun x ↦ g (z.1,x)) (fun x ↦ a (z.1,x)) _)
  rw [power,power,power,dot_mul B ha hg,dot_symm B g (a*g),dot_symm B a (a*g),
    dot_mul B ha hg,dot_mul B ha hg,dot_symm B a g,dt_mul ha hg]
  linarith only [h₁,sq_nonneg (a z*dt g z-g z*dt a z)]

theorem power_post (B : Body d X) (ha : Reg d a) {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l)
    (z : ℝ × X) :
    power B (l ∘ a) z = deriv l (a z)^2 * power B a z := by
  rw [power,power,dot_post B ha hl,dot_symm B a (l ∘ a),dot_post B ha hl,dt_post ha hl]
  ring

theorem power_conj (B : Body d X) (hφ : Reg d φ) (hg : Reg d g) (s : ℝ) (z : ℝ × X) :
    let a := conj s φ g
    e s (φ z)^2 * power B g z ≤
      2*(power B a z + s^2 * power B φ z * a z^2) := by
  have hh := power_mul B ((e_reg (-s)).contMDiff.comp hφ) (conj_reg hφ hg s) z
  change power B (conj (-s) φ (conj s φ g)) z ≤ _ at hh
  rw [conj_neg,power_post B hφ (e_reg (-s)),e_deriv,Function.comp_apply] at hh
  dsimp only
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
  calc
    _ = (e s (φ z) * e (-s) (φ z))^2 *
        (2 * (power B (conj s φ g) z +
          s^2 * power B φ z * (conj s φ g z)^2)) := by ring
    _ = _ := by rw [e_cancel,one_pow,one_mul]

end Lorentz

end RobustWave
