module

public import Solution.CutoffTerms

/-! An integrated commutator estimate separates the wave operator of the original field from the terms supported on the transition region. -/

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

namespace EdgeWeight
variable (P : EdgeWeight C χ) (T : Temporal b χ)

theorem square_terms (x y z : ℝ) : (x+y+z)^2 ≤ 2*x^2 + 4*y^2 + 4*z^2 := by
  linarith only [sq_nonneg (x-y-z),sq_nonneg (y-z)]

omit [BorelSpace X] [SecondCountableTopology X] in
theorem commutator_point (ha : Reg d a) (hs : 0 ≤ s) (x : ℝ × X)
    (hp : power B χ x ≤ s) (hb : |box B χ x| ≤ s) :
    wt s C.φ x * box B (cut χ a) x^2 ≤ 2*(wt s C.φ x * cut χ (box B a) x^2) +
      4*s^2*(wt s P.θ x * a x^2) + 16*s*(wt s P.θ x*T.τ x^2*power B a x) := by
  rw [check_product B ha]
  have h1 := mul_le_mul_of_nonneg_left
    (square_terms (cut χ (box B a) x) (a x * box B χ x) (2*G B χ a x)) (wt_nonneg s C.φ x)
  by_cases he : x ∈ edge χ
  · have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (wt_mono hs (P.high x he)) (sq_le_sq.mpr (hb.trans (le_abs_self _)))
        (sq_nonneg _) (wt_nonneg _ _ _)) (sq_nonneg (a x))
    have h3 := mul_le_mul (wt_mono hs (P.high x he))
      ((G_sq B χ a x).trans (mul_le_mul_of_nonneg_right hp (power_nonneg B a x)))
      (sq_nonneg _) (wt_nonneg _ _ _)
    rw [(T.flat he.1).1]
    linarith only [h1,h2,h3]
  obtain ⟨_,h2,h3⟩ := flat_off_edge B he
  rw [h2,h3]
  have h4 := mul_nonneg (wt_nonneg s C.φ x) (sq_nonneg (cut χ (box B a) x))
  have h5 := mul_nonneg (sq_nonneg s) (mul_nonneg (wt_nonneg s P.θ x) (sq_nonneg (a x)))
  have h6 := mul_nonneg hs (mul_nonneg (mul_nonneg (wt_nonneg s P.θ x)
    (sq_nonneg (T.τ x))) (power_nonneg B a x))
  linarith only [h4,h5,h6]

theorem commutator (hB : Admissible B) :
    ∀ᶠ s in atTop, ∀ a, Reg d a →
      N B b s C.φ (box B (cut χ a)) ≤ 2*N B b s C.φ (cut χ (box B a)) +
        4*s^2*N B b s P.θ a + 16*s*T.energy B s P.θ a := by
  filter_upwards [eventually_ge_atTop (0:ℝ),fixed_bound hB b (power_reg hB χ.contMDiff).continuous,
    fixed_bound hB b (box_reg hB χ.contMDiff).continuous] with s hs hp hb
  intro a ha
  have h1 := (N_int hB b s C.pos.reg (cut_reg χ (box_reg hB ha))).const_mul 2
  have h2 := (N_int hB b s P.reg ha).const_mul (4*s^2)
  have h3 := (T.energy_int hB P.reg ha s).const_mul (16*s)
  have h := integral_mono_ae (N_int hB b s C.pos.reg (box_reg hB (cut_reg χ ha)))
    ((h1.add h2).add h3) ((slab_mem hB b).mono fun x hx ↦ P.commutator_point T ha hs x
      ((le_abs_self _).trans (hp x hx)) (hb x hx))
  erw [integral_add (h1.add h2) h3,integral_add h1 h2] at h
  simp only [integral_const_mul] at h
  exact h

end EdgeWeight
end Lorentz

end RobustWave
