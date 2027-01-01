module

public import Solution.FilteredSource

/-! Polynomial weighted control of the spatial derivatives on the time cutoff. This is used only for errors supported away from the target. -/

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

theorem boxN (hB : Admissible B) (hφ : Reg d φ)
    (ha : Reg d a) (ht : ∀ x ∈ J b ×ˢ B.D, |dt T.τ x| ≤ s) :
    N B b s φ (box B (T.v (s^2) a)) ≤
      2*N B b s φ (T.Y (s^2) B a) + 8*s^6*N B b s φ a := by
  refine N_le_add hB hφ hφ (box_reg hB (T.v_reg _ ha)) (T.Y_reg _ hB ha) ha ?_
  intro x hx
  have h1 := mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((ht x hx).trans (le_abs_self _)))
    (show 0 ≤ s^4 * a x^2 by positivity)
  have h2 : box B (T.v (s^2) a) x ^ 2 ≤
      2*T.Y (s^2) B a x ^ 2 + 8*s^6 * a x^2 := by
    simp only [Y,Pi.add_apply,Pi.mul_apply]
    linarith only [h1,sq_nonneg (box B (T.v (s^2) a) x + 4*s^2*dt T.τ x*a x)]
  linarith only [mul_le_mul_of_nonneg_left h2 (wt_nonneg s φ x)]

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem conj_bound {z' : ℝ × X} (B : Body d X) (hφ : Reg d φ)
    (hs : 1 ≤ s) (hτ : power B T.τ z' ≤ s) (hp : power B φ z' ≤ s) :
    power B (conj s φ T.τ) z' ≤ 4*s^3 * wt s φ z' := by
  have h := power_mul B ((e_reg s).contMDiff.comp hφ) T.reg z'
  rw [power_post B hφ (e_reg s),e_deriv,Function.comp_apply] at h
  have h1 := mul_le_mul_of_nonneg_left (hτ.trans (le_self_pow₀ hs (by decide : (3:ℕ) ≠ 0)))
    (sq_nonneg (e s (φ z')))
  have h2 := mul_le_mul_of_nonneg_left hp (sq_nonneg (e s (φ z') * s))
  have h3 := mul_le_of_le_one_left (mul_nonneg (sq_nonneg (e s (φ z') * s))
    (power_nonneg B φ z')) (sq01 (T.bound z'))
  rw [conj,wt]
  linarith only [h,h1,h2,h3]

def energy (B : Body d X) (s : ℝ) (φ a : ℝ × X → ℝ) :=
  ∫ x, wt s φ x * T.τ x^2 * power B a x ∂slab B.vol b

theorem energy_int (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) :
    Integrable (fun x ↦ wt s φ x * T.τ x^2 * power B a x) (slab B.vol b) :=
  hB.slab_int _ (((wt_reg hφ s).continuous.mul (T.reg.continuous.pow 2)).mul
    (power_reg hB ha).continuous)

theorem energy_le (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (s : ℝ) :
    T.energy B s φ a ≤ D B b s φ a := by
  refine integral_mono (T.energy_int hB hφ ha s) (D_int hB b s hφ ha) ?_
  exact fun x ↦ mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (wt_nonneg _ _ _) (sq01 (T.bound _))) (power_nonneg _ _ _)

theorem gradientN (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ)
    (ha : Reg d a) (hw : ∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) (hs : 1 ≤ s)
    (hτ : ∀ x ∈ J b ×ˢ B.D, power B T.τ x ≤ s)
    (hp : ∀ x ∈ J b ×ˢ B.D, power B φ x ≤ s) :
    T.energy B s φ a ≤
      4*N B b s φ (dt a) + (1+16*s^3)*N B b s φ a + N B b s φ (box B a) := by
  have he : Ends b (conj s φ T.τ) := by intro t ht x; simp [T.ends t ht x]
  have h1 (x) : conj s φ T.τ x^2 ≤ wt s φ x := by
    rw [conj_apply,mul_pow,wt]
    exact mul_le_of_le_one_right (sq_nonneg _) (sq01 (T.bound _))
  have hh := caccioppoli hB hb hφ (conj_reg hφ T.reg s) ha he hw h1
    (fun x hx ↦ T.conj_bound B hφ hs (hτ _ hx) (hp _ hx))
  simpa only [energy,conj_apply,mul_pow,wt,show 4*(4*s^3) = 16*s^3 by ring] using hh
end Temporal
end Lorentz

end RobustWave
