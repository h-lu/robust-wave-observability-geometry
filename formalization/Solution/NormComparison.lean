module

public import Solution.WeightedCaccioppoli

/-! Pointwise comparison rules for squared weighted norms and spatial-time derivatives. -/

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

variable {K L : ℝ}

theorem N_le (hB : Admissible B) (hφ : Reg d φ) (hψ : Reg d ψ) (ha : Reg d a) (hg : Reg d g)
    (h : ∀ x ∈ J b ×ˢ B.D, wt s φ x * a x^2 ≤ K * (wt s ψ x * g x^2)) :
    N B b s φ a ≤ K*N B b s ψ g := by
  unfold N
  rw [← integral_const_mul]
  exact integral_mono_ae (N_int hB b s hφ ha) ((N_int hB b s hψ hg).const_mul K)
    ((slab_mem hB b).mono h)

theorem N_le_add (hB : Admissible B) (hφ : Reg d φ) (hψ : Reg d ψ)
    (ha : Reg d a) (hg : Reg d g) (hr : Reg d r)
    (h : ∀ x ∈ J b ×ˢ B.D, wt s φ x * a x^2 ≤
      K * (wt s ψ x * g x^2) + L * (wt s ψ x * r x^2)) :
    N B b s φ a ≤ K*N B b s ψ g + L*N B b s ψ r := by
  have hg' := (N_int hB b s hψ hg).const_mul K
  have hr' := (N_int hB b s hψ hr).const_mul L
  unfold N
  rw [← integral_const_mul,← integral_const_mul,← integral_add hg' hr']
  exact integral_mono_ae (N_int hB b s hφ ha) (hg'.add hr') ((slab_mem hB b).mono h)

theorem N_le_D (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (b s : ℝ) :
    N B b s φ (dt a) ≤ D B b s φ a :=
  integral_mono (N_int hB b s hφ (dt_reg ha)) (D_int hB b s hφ ha)
    fun x ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (gradDot_self_nonneg _ _ _))
      (wt_nonneg _ _ _)

theorem N_mono (hB : Admissible B) (hφ : Reg d φ) (ha : Reg d a) (hg : Reg d g)
    (h : ∀ x, a x^2 ≤ g x^2) (b s : ℝ) : N B b s φ a ≤ N B b s φ g :=
  integral_mono (N_int hB b s hφ ha) (N_int hB b s hφ hg)
    fun x ↦ mul_le_mul_of_nonneg_left (h x) (wt_nonneg _ _ _)

omit [BorelSpace X] [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] in
theorem fixed_bound (hB : Admissible B) (b : ℝ) (ha : Continuous a) :
    ∀ᶠ s in atTop, ∀ x ∈ J b ×ˢ B.D, |a x| ≤ s := by
  obtain ⟨L,hL⟩ := ((isCompact_Icc (a := -b) (b := b)).prod hB.2.1).exists_bound_of_continuousOn
    ha.continuousOn
  exact (eventually_ge_atTop L).mono fun s hs x hx ↦
    (Real.norm_eq_abs _).symm.trans_le ((hL x hx).trans hs)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem rate_bound (hB : Admissible B) (b : ℝ) (hφ : Reg d φ) :
    ∀ᶠ s in atTop, ∀ x ∈ J b ×ˢ B.D, 4*(s * dt φ x) ≤ s^2 := by
  filter_upwards [fixed_bound hB b (a := fun x ↦ 4*dt φ x)
    (continuous_const.mul (dt_reg hφ).continuous),eventually_ge_atTop (0:ℝ)] with s h hs
  intro x hx
  have he := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h x hx)) hs
  linarith only [he]

theorem sq01 {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : c^2 ≤ 1 := by nlinarith [hc.1,hc.2]
end Lorentz

end RobustWave
