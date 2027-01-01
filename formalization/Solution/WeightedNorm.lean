module

public import Solution.TemporalCut

/-! Weighted squared norms and a nonnegative time flux at the right endpoint. -/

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

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b

def wt (s : ℝ) (φ : ℝ × X → ℝ) (x : ℝ × X) := e s (φ x)^2

def N (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) :=
  ∫ x, wt s φ x * a x^2 ∂slab B.vol b

def D (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) :=
  ∫ x, wt s φ x * power B a x ∂slab B.vol b

omit [TopologicalSpace X] [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] in
theorem wt_mono (hs : 0 ≤ s) (h : φ z ≤ ψ z) : wt s φ z ≤ wt s ψ z :=
  pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs)) 2

omit [TopologicalSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] in
theorem wt_nonneg (s : ℝ) (φ : ℝ × X → ℝ) (z : ℝ × X) : 0 ≤ wt s φ z := sq_nonneg _

omit [MeasurableSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem wt_reg (hφ : Reg d φ) (s : ℝ) : Reg d (wt s φ) := by
  have h := (e_reg s).contMDiff.comp hφ
  unfold wt
  simpa only [sq,Function.comp_def] using! h.mul h

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [MeasurableSpace X] [IsManifold (Iₑ d) ∞ X] in
theorem dt_wt (hφ : Reg d φ) (s : ℝ) (x : ℝ × X) :
    dt (wt s φ) x = 2 * s * dt φ x * wt s φ x := by
  have h := (e_reg s).contMDiff.comp hφ
  rw [show wt s φ = (e s ∘ φ) * (e s ∘ φ) by funext x; simp [wt,sq],
    dt_mul h h,dt_post hφ (e_reg s),e_deriv]
  simp only [Function.comp_apply,Pi.mul_apply]
  ring

omit [IsManifold (Iₑ d) ∞ X] in
theorem slab_mem (hB : Admissible B) (b : ℝ) :
    ∀ᵐ x ∂slab B.vol b, x ∈ J b ×ˢ B.D := by
  have := hB.volumeFacts.finite
  exact slab_support b hB.2.1.measurableSet hB.volumeFacts.ae_mem

theorem N_int (hB : Admissible B) (b s : ℝ) (hφ : Reg d φ) (ha : Reg d a) :
    Integrable (fun x ↦ wt s φ x * a x^2) (slab B.vol b) :=
  hB.slab_int _ ((wt_reg hφ s).continuous.mul (ha.continuous.pow 2))

theorem D_int (hB : Admissible B) (b s : ℝ) (hφ : Reg d φ) (ha : Reg d a) :
    Integrable (fun x ↦ wt s φ x * power B a x) (slab B.vol b) :=
  hB.slab_int _ ((wt_reg hφ s).continuous.mul (power_reg hB ha).continuous)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem N_nonneg (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) : 0 ≤ N B b s φ a :=
  integral_nonneg fun x ↦ mul_nonneg (wt_nonneg s φ x) (sq_nonneg _)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem D_nonneg (B : Body d X) (b s : ℝ) (φ a : ℝ × X → ℝ) : 0 ≤ D B b s φ a :=
  integral_nonneg fun x ↦ mul_nonneg (wt_nonneg s φ x) (power_nonneg B a x)

theorem time_flux (hB : Admissible B) (hb : -b ≤ b) (ha : Reg d a)
    (hz : ∀ x, a (-b,x) = 0) (hp : ∀ x, 0 ≤ a (b,x)) :
    0 ≤ ∫ z, dt a z ∂μ := by
  have := hB.volumeFacts.finite
  have ht : b ∈ J b := ⟨hb,le_rfl⟩
  have hd := (dt_reg ha).continuous
  have hg := hB.slab_int b hd
  have hh := integrated_FTC ht hg
    (.of_forall fun x ↦ (hd.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn)
    (hB.vol_int (space_reg ha b).continuous.continuousOn)
    (hB.vol_int (space_reg ha (-b)).continuous.continuousOn)
    (.of_forall fun x t _ ↦ time_hasDeriv ha t x)
  simp only [hz,integral_zero,zero_add] at hh
  rw [slab,integral_prod _ hg,show (∫ r in J b, ∫ x, dt a (r,x) ∂B.vol) =
    ∫ x, a (b,x) ∂B.vol from hh.symm]
  exact integral_nonneg hp
end Lorentz

end RobustWave
