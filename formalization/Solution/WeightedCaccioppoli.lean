module

public import Solution.Relaxation

/-! A local gradient estimate by the Green formula with compact time support and zero Dirichlet boundary data. -/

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

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem G_sq (B : Body d X) (a g : ℝ × X → ℝ) (x : ℝ × X) :
    G B a g x ^ 2 ≤ power B a x * power B g x := by
  have h₁ : 0 ≤ dot B a a x := gradDot_self_nonneg _ _ _
  have h₂ : 0 ≤ dot B g g x := gradDot_self_nonneg _ _ _
  have h₃ : dot B a g x^2 ≤ dot B a a x * dot B g g x := gradDot_cs B _ _ _
  rw [G,power,power]
  linarith only [h₃,twice_cross (u := -dt g x) (v := dt a x) h₁ h₂ h₃]

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem caccioppoli_point (B : Body d X) (ha : Reg d a) (hg : Reg d g) (x : ℝ × X) :
    a x^2 * power B g x ≤ 2*div B (a*a*g) g x + 4*a x^2 * dt g x^2 +
      a x^2 * g x^2 + a x^2 * box B g x^2 + 4*g x^2 * power B a x := by
  have hc := twice_cross (u := -2*g x) (v := a x) (power_nonneg B a x)
    (power_nonneg B g x) (G_sq B a g x)
  rw [div,G_mul B (ha.mul ha) hg,G_mul B ha ha]
  have he : G B g g x = power B g x - 2*dt g x ^2 := by rw [G,power]; ring
  simp only [Pi.mul_apply,he]
  linarith only [hc,sq_nonneg (a x*(g x + box B g x))]

theorem zero_div (hB : Admissible B) (hb : -b ≤ b)
    (ha : Reg d a) (hg : Reg d g) (he : Ends b a) (hw : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0) :
    ∫ z, div B (a*a*g) g z ∂μ = 0 := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  rw [green hB hb ((ha.mul ha).mul hg) hg (by intro t ht x; simp [he t ht x])]
  apply integral_eq_zero_of_ae
  filter_upwards [slab_support b isClosed_frontier.measurableSet hB.area_ae] with x hx
  simp [hw _ _ hx.2]

theorem caccioppoli (hB : Admissible B) (hb : -b ≤ b)
    (hφ : Reg d φ) (ha : Reg d a) (hg : Reg d g)
    (he : Ends b a) (hw : ∀ t, ∀ x ∈ frontier B.D, g (t,x) = 0)
    (h1 : ∀ x, a x^2 ≤ wt s φ x) {K : ℝ}
    (h2 : ∀ x ∈ J b ×ˢ B.D, power B a x ≤ K * wt s φ x) :
    (∫ x, a x^2 * power B g x ∂μ) ≤
      4*N B b s φ (dt g) + (1+4*K)*N B b s φ g + N B b s φ (box B g) := by
  have hi := hB.slab_int b ((ha.continuous.pow 2).mul (power_reg hB hg).continuous)
  have hj := (hB.slab_int b (div_reg hB ((ha.mul ha).mul hg) hg).continuous).const_mul 2
  have ht := (N_int hB b s hφ (dt_reg hg)).const_mul 4
  have hu := (N_int hB b s hφ hg).const_mul (1+4*K)
  have hv := N_int hB b s hφ (box_reg hB hg)
  have hh := integral_mono_ae hi (((hj.add ht).add hu).add hv) (by
    filter_upwards [slab_mem hB b] with x hx
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    linarith only [caccioppoli_point B ha hg x,
      mul_le_mul_of_nonneg_right (h2 x hx) (sq_nonneg (g x)),
      mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg (g x)),
      mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg (dt g x)),
      mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg (box B g x))])
  erw [integral_add ((hj.add ht).add hu) hv,integral_add (hj.add ht) hu,integral_add hj ht] at hh
  simp only [integral_const_mul,zero_div hB hb ha hg he hw,mul_zero,zero_add] at hh
  exact hh
end Lorentz

end RobustWave
