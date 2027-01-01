module

public import Solution.NoVanishing

/-! Uniform finite order lower bound of Appendix C on compact smooth parameter families, with the actual squared denominator kept in the conclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
namespace Family
variable (P : Family E) {z : Point E}

def Valid (K : Set E) :=
  ∀ y ∈ K, P.ε y = 0 → P.μ y ≠ 0 ∧ (P.L.diag = 0 → P.g₁ y ≠ 0 ∧ P.l₁ y ≠ 0)

theorem sequence {Z : ℕ → Point E} {d : ℕ → ℝ}
    (ht : Tendsto Z atTop (𝓝 z)) (hd : Tendsto d atTop (𝓝 0))
    (he : ∀ n, 0 < P.ε (Z n).1 ∧ P.ε (Z n).1 ≤ d n)
    (hD : ∀ n, P.C.D (Z n) < d n ^ 2 * P.ε (Z n).1 ^ 4) :
    P.J.Vanishing P.h z Z := by
  have he' : P.ε z.1 = 0 :=
    tendsto_nhds_unique (((lift_reg P.se).continuous.tendsto z).comp ht)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun n ↦ (he n).1.le) (fun n ↦ (he n).2))
  have h {f : Field E} (hf : ∀ y, f y ^ 2 ≤ P.C.D y) :
      Scaled Z (P.J.ε^2) f 0 := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ ↦ abs_nonneg _)
    intro n
    change |f (Z n) / P.ε (Z n).1 ^ 2| ≤ d n
    have he0 := (he n).1
    have h1 := he0.trans_le (he n).2
    rw [abs_div,abs_of_pos (pow_pos he0 _),div_le_iff₀ (by positivity)]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,← pow_mul]
    exact (hf _).trans (hD n).le
  refine ⟨P.sh,P.radial_lift P.sg,P.radial_lift P.sm,P.radial_lift P.sl,he',
    fun n ↦ (he n).1,ht,?_,?_,?_,?_⟩
  · apply h (f := P.C.h)
    intro y
    simp only [Repair.D,Pi.add_apply,Pi.pow_apply]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  · apply h (f := P.C.h₁)
    intro y
    simp only [Repair.D,Pi.add_apply,Pi.pow_apply]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  · apply h (f := P.C.h₂)
    intro y
    simp only [Repair.D,Pi.add_apply,Pi.pow_apply]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
  · apply h (f := P.C.h₃)
    intro y
    simp only [Repair.D,Pi.add_apply,Pi.pow_apply]
    exact le_add_of_nonneg_left (by positivity)

theorem finite_order (hK : IsCompact K) (hv : P.Valid K) (hc : P.Cut) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Point E, z.1 ∈ K → 0 < P.ε z.1 → P.ε z.1 ≤ r →
      r^2 * P.ε z.1^4 ≤ P.C.D z := by
  by_contra! hn
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bad (n : ℕ) : ∃ y ∈ cell K, (0 < P.ε y.1 ∧ P.ε y.1 ≤ d n) ∧
      P.C.D y < d n ^ 2 * P.ε y.1 ^ 4 := by
    obtain ⟨y,hy,he,he',h⟩ := hn (d n) (by unfold d; positivity)
    obtain ⟨p,q,hs⟩ := shift_cell hy
    have e : (y - shift p q).1 = y.1 := by simp [shift]
    exact ⟨_,hs,by rw [e]; exact ⟨he,he'⟩,by rwa [e,(P.periods p q).1.sub_eq]⟩
  choose u hu he hD using bad
  obtain ⟨y,hy,φ,hφ,ht⟩ := (cell_compact hK).tendsto_subseq hu
  have S := P.sequence ht (hd.comp hφ.tendsto_atTop) (fun n ↦ he (φ n)) (fun n ↦ hD (φ n))
  exact P.no_vanishing S hc (hv y.1 hy.1 S.ez).1 (hv y.1 hy.1 S.ez).2

end Family

end Layer

end RobustWave
