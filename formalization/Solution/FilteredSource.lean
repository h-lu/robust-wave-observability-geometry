module

public import Solution.NormComparison

/-! Weighted bounds for the causal primitive, its velocity, and the corrected source. -/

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

variable {w : ℝ × X → Vec n} {A : Potential X n}

local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Reg" m:max a:max => ContMDiff (Iₛ m) Iᵣ ∞ a
namespace Lorentz
variable {a g r q φ ψ : ℝ × X → ℝ} {β : ℝ}

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

variable {χ : SmoothBumpFunction (Iₛ d) z}
namespace Temporal
variable (T : Temporal b χ)

theorem τN (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) :
    N B b s φ (T.τ*a) ≤ N B b s φ a := by
  refine N_mono hB hφ (T.reg.mul ha) ha ?_ b s
  intro x
  rw [Pi.mul_apply,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (sq01 (T.bound _))

theorem vN (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hs : 1 ≤ s)
    (hL : ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ s^2) :
    N B b s φ (T.v (s^2) a) ≤ 4*N B b s φ a :=
  (relax_single hB hb hφ (T.v_reg _ ha) (T.reg.mul ha) (T.v_initial _ _)
    (one_le_pow₀ hs) (fun x ↦ congrFun (T.dv _ ha) x) hL).trans
      (mul_le_mul_of_nonneg_left (T.τN hB hφ ha s) (by norm_num))

theorem velocityN (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) :
    N B b s φ (dt (T.v (s^2) a)) ≤ 2*s^4*N B b s φ a + 2*s^4*N B b s φ (T.v (s^2) a) := by
  refine N_le_add hB hφ hφ (dt_reg (T.v_reg _ ha)) ha (T.v_reg _ ha) ?_
  intro x _
  rw [T.dv _ ha]
  simp only [Pi.sub_apply,Pi.mul_apply]
  have h1 := mul_nonneg (show 0 ≤ s^4 * wt s φ x from mul_nonneg (by positivity) (wt_nonneg _ _ _)) (sq_nonneg (T.τ x*a x + T.v (s^2) a x))
  have h2 := mul_le_mul_of_nonneg_right (sq01 (T.bound x))
    (mul_nonneg (mul_nonneg (sq_nonneg (a x)) (by positivity : 0 ≤ s^4)) (wt_nonneg s φ x))
  linarith only [h1,h2]

theorem inputN (hB : Admissible B) (hφ : Reg d φ)
    (ha : Reg d a) (hs : 1 ≤ s)
    (ht : ∀ x ∈ J b ×ˢ B.D, |dt T.τ x| ≤ s)
    (htt : ∀ x ∈ J b ×ˢ B.D, |dt (dt T.τ) x| ≤ s) :
    N B b s φ (T.input (s^2) B a) ≤
      2*N B b s φ (box B a) + 18*s^6*N B b s φ a := by
  refine N_le_add hB hφ hφ (T.input_reg _ hB ha) (box_reg hB ha) ha ?_
  intro x hx
  let r := dt (dt T.τ) x + 2*s^2*dt T.τ x
  have hr : |r| ≤ 3*s^3 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*s^2)]
    linarith only [htt x hx,le_self_pow₀ hs (by decide : (3:ℕ) ≠ 0),
      mul_le_mul_of_nonneg_left (ht x hx) (by positivity : 0 ≤ 2*s^2)]
  have h1 := mul_le_mul_of_nonneg_right (sq01 (T.bound x)) (sq_nonneg (box B a x))
  have h2 := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _))) (sq_nonneg (a x))
  have h3 : (T.τ x*box B a x + r*a x)^2 ≤ 2 * box B a x^2 + 18*s^6*a x^2 := by
    linarith only [h1,h2,sq_nonneg (T.τ x*box B a x-r*a x)]
  change wt s φ x * (T.τ x*box B a x + r*a x)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h3 (wt_nonneg s φ x)]

theorem YN (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hs : 1 ≤ s)
    (hL : ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ s^2)
    (ht : ∀ x ∈ J b ×ˢ B.D, |dt T.τ x| ≤ s)
    (htt : ∀ x ∈ J b ×ˢ B.D, |dt (dt T.τ) x| ≤ s) :
    N B b s φ (T.Y (s^2) B a) ≤
      8*N B b s φ (box B a) + 72*s^6*N B b s φ a := by
  have hh := relax_single hB hb hφ (T.Y_reg _ hB ha) (T.input_reg _ hB ha)
    (T.Y_initial _ B ha) (one_le_pow₀ hs) (T.dY _ hB ha) hL
  linarith only [hh,T.inputN hB hφ ha hs ht htt]
end Temporal
end Lorentz

end RobustWave
