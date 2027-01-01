module

public import Solution.CutoffOperator

/-! Inside the cutoff, recover the displacement by one time derivative. The source is estimated by the same first-order equation applied to the corrected wave operator. -/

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

variable {F E₀ G₀ A₀ : Set (ℝ × X)}
  {C : Contact B b E₀ F z}

variable {χ : SmoothBumpFunction (Iₛ d) z}

def principal (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) :=
  s^3*N B b s φ a + s*D B b s φ a

namespace Temporal
variable (T : Temporal b χ)

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem cut_Y (B : Body d X) (l : ℝ) (a : ℝ × X → ℝ) :
    cut χ (T.Y l B a) = cut χ (box B (T.v l a)) := by
  funext x
  by_cases hx : χ x = 0
  · simp [hx]
  simp [Y,(T.flat (bump_support hx)).2.1]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem cut_input (B : Body d X) (l : ℝ) (a : ℝ × X → ℝ) :
    cut χ (T.input l B a) = cut χ (box B a) := by
  funext x
  by_cases hx : χ x = 0
  · simp [hx]
  obtain ⟨h₁,h₂,h₃⟩ := T.flat (bump_support hx)
  simp [input,h₁,h₂,h₃]

theorem cut_source (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hs : 1 ≤ s)
    (hL : ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ s^2) :
    N B b s φ (cut χ (box B (T.v (s^2) a))) ≤
      4*N B b s φ (cut χ (box B a)) + 4*N B b s φ (dt χ * T.Y (s^2) B a) := by
  rw [← T.cut_Y,← T.cut_input B (s^2) a]
  refine relax hB hb hφ (cut_reg χ (T.Y_reg _ hB ha)) (cut_reg χ (T.input_reg _ hB ha))
    ((dt_reg χ.contMDiff).mul (T.Y_reg _ hB ha))
    (fun x ↦ by simp [T.Y_initial _ B ha]) (one_le_pow₀ hs) ?_ hL
  intro x
  rw [cut,dt_mul χ.contMDiff (T.Y_reg _ hB ha),T.dY _ hB ha,cut_apply,Pi.mul_apply,Pi.mul_apply]
  ring

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem inverse (ha : Reg d a) (l : ℝ) (x : ℝ × X) :
    l*cut χ a x = l*cut χ (T.v l a) x + dt (cut χ (T.v l a)) x - (dt χ*T.v l a) x := by
  rw [cut,cut,dt_mul χ.contMDiff (T.v_reg l ha),T.dv _ ha]
  simp only [Pi.mul_apply,Pi.sub_apply]
  by_cases hx : χ x = 0
  · rw [hx]; ring
  rw [(T.flat (bump_support hx)).1]
  ring

theorem inverse_square {u v t q s : ℝ} (hs : 1 ≤ s)
    (he : s^2*u = s^2*v+t-q) :
    s^3*u^2 ≤ 3*s^3*v^2+3*t^2+3*q^2 := by
  have h : (s^2*u)^2 ≤ 3*(s^2*v)^2+3*t^2+3*q^2 := by
    rw [he]
    linarith only [sq_nonneg (s^2*v-t),sq_nonneg (s^2*v+q),sq_nonneg (t+q)]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < s)
  linarith only [h,mul_le_mul_of_nonneg_right hs (sq_nonneg t),
    mul_le_mul_of_nonneg_right hs (sq_nonneg q)]

theorem inverseN (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a)
    (hs : 1 ≤ s) :
    s^3*N B b s φ (cut χ a) ≤
      3*principal B b s φ (cut χ (T.v (s^2) a)) + 3*N B b s φ (dt χ*T.v (s^2) a) := by
  have hv := cut_reg χ (T.v_reg (s^2) ha)
  have h1 := (N_int hB b s hφ hv).const_mul (3*s^3)
  have h2 := (N_int hB b s hφ (dt_reg hv)).const_mul 3
  have h3 := (N_int hB b s hφ ((dt_reg χ.contMDiff).mul (T.v_reg (s^2) ha))).const_mul 3
  have he := integral_mono ((N_int hB b s hφ (cut_reg χ ha)).const_mul (s^3))
    ((h1.add h2).add h3) (fun x ↦ by
      simp only [Pi.add_apply]
      linarith only [mul_le_mul_of_nonneg_left (inverse_square hs (T.inverse ha (s^2) x))
        (wt_nonneg s φ x)])
  erw [integral_add (h1.add h2) h3,integral_add h1 h2] at he
  simp only [integral_const_mul] at he
  have hD := (N_le_D hB hφ hv b s).trans
    (le_mul_of_one_le_left (D_nonneg _ _ _ _ _) hs)
  unfold principal
  unfold N at *
  linarith only [he,hD]

end Temporal
end Lorentz

end RobustWave
