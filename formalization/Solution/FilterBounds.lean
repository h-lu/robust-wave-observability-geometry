module

public import Solution.FilteredGradient

/-! Uniform bounds for a whole family of smooth scalar fields. All thresholds precede the fields. -/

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

theorem polynomial {U P W V A D s : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ U) (hp : 0 ≤ P)
    (hw : W ≤ 4*U) (hv : V ≤ 2*s^4*U + 2*s^4*W) (ha : A ≤ 8*P + 72*s^6*U)
    (hd : D ≤ 4*V + (1+16*s^3)*W + (2*A+8*s^6*U)) :
    A ≤ 80*s^6*(U+P) ∧ D ≤ 300*s^6*(U+P) := by
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 6) hs) hu
  have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 6) hs) hp
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 3 ≤ 6)) hu
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (by decide : 4 ≤ 6)) hu
  constructor
  · linarith only [ha,h1,h2,hu,hp]
  · linarith only [hd,hv,ha,h1,h2,h3,h4,hu,hp,
      mul_le_mul_of_nonneg_left hw (show 0 ≤ 8*s^4+1+16*s^3 by positivity)]

theorem estimates (hB : Admissible B) (hb : -b ≤ b) (hφ : Reg d φ) :
    ∀ᶠ s in atTop, ∀ a, Reg d a → (∀ t, ∀ x ∈ frontier B.D, a (t,x) = 0) →
      let E := N B b s φ a + N B b s φ (box B a)
      N B b s φ (T.v (s^2) a) ≤ 4*N B b s φ a ∧
      N B b s φ (T.Y (s^2) B a) ≤ 80*s^6*E ∧
      T.energy B s φ (T.v (s^2) a) ≤ 300*s^6*E := by
  filter_upwards [eventually_ge_atTop (1:ℝ),rate_bound hB b hφ,
      fixed_bound hB b (dt_reg T.reg).continuous,fixed_bound hB b (dt_reg (dt_reg T.reg)).continuous,
      fixed_bound hB b (power_reg hB hφ).continuous,fixed_bound hB b (power_reg hB T.reg).continuous]
    with s hs hL ht htt hp hτ
  intro a ha hw
  have hv := T.vN hB hb hφ ha hs hL
  have hg := T.gradientN hB hb hφ (T.v_reg (s^2) ha) (T.v_wall _ hw) hs
    (fun x hx ↦ (le_abs_self _).trans (hτ x hx)) (fun x hx ↦ (le_abs_self _).trans (hp x hx))
  exact ⟨hv,polynomial hs (N_nonneg _ _ _ _ _) (N_nonneg _ _ _ _ _) hv
    (T.velocityN hB hφ ha s) (T.YN hB hb hφ ha hs hL ht htt)
    (hg.trans (add_le_add le_rfl (T.boxN hB hφ ha ht)))⟩
end Temporal
end Lorentz

end RobustWave
