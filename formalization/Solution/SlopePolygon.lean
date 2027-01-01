module

public import Solution.SlopeStep

/-! Along a line the cost is proportional to the square of each step. A subdivision with arbitrarily many steps removes that error. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Sums

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {x : E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}
    {L : E →L[ℝ] E →L[ℝ] ℝ} {p q : E →L[ℝ] ℝ} {r C : ℝ}


def stepCost (L : E →L[ℝ] E →L[ℝ] ℝ) (C : ℝ) (v : E) :=
  C * ‖v‖^2 + |L v v| / 2

theorem price_line (v : E) (a b : ℝ) :
    Price L C (a • v) (b • v) (L (a • v)) = stepCost L C v * (b-a)^2 := by
  rw [Price,← sub_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [show (b-a) * (a * L v v) - (b * (b * L v v) - a * (a * L v v))/2 =
    -(L v v * (b-a)^2/2) by ring,abs_neg,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (b-a)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  unfold stepCost
  ring

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {a b : ι → E} {v w : E}

theorem subdivision (hx : x ∈ S) (hs : FullDirections S x) (ht : Tendsto t l (𝓝[>] 0))
    (ha : Tendsto a l (𝓝 v)) {n : ℕ} (hn : 0 < n) :
    ∃ w : ℕ → ι → E, (∀ i, w 0 i = 0) ∧ (∀ i, w n i = a i) ∧
      (∀ j ≤ n, Tendsto (w j) l (𝓝 ((j / (n : ℝ)) • v))) ∧
      ∀ i, 0 < t i → ∀ j < n, x + t i • w j i ∈ S := by
  choose y hy hz using hs
  let w := fun (j : ℕ) (i : ι) ↦ if j = 0 then 0 else if j = n then a i
    else y ((j / (n : ℝ)) • v) (t i)
  refine ⟨w,fun i ↦ by simp [w],fun i ↦ by simp [w,hn.ne'],?_,?_⟩
  · intro j _
    by_cases hj : j = 0
    · simp [hj,w,tendsto_const_nhds]
    by_cases he : j = n
    · have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      simpa [w,he,hn.ne',hp] using ha
    simpa [w,hj,he,Function.comp_def] using (hy ((j / (n : ℝ)) • v)).comp ht
  intro i hi j hj
  by_cases ho : j = 0
  · simpa [w,ho] using hx
  simpa [w,ho,hj.ne] using hz ((j / (n : ℝ)) • v) (t i) hi

theorem polygon (h : Touched f g S C) (hx : x ∈ S) (hs : FullDirections S x)
    (hd : HasFDerivWithinAt g L S x) (ht : Tendsto t l (𝓝[>] 0))
    (ha : Tendsto a l (𝓝 v)) {n : ℕ} (hn : 0 < n) :
    ∃ b : ι → ℝ, Tendsto b l (𝓝 (stepCost L C v / n)) ∧
      ∀ᶠ i in l, |Remainder f (g x) x L (t i) (a i)| ≤ b i := by
  obtain ⟨w,h₀,hₙ,hw,hm⟩ := subdivision hx hs ht ha hn
  let p := fun j i ↦ Price L C (w j i) (w (j+1) i)
    ((t i)⁻¹ • (g (x+t i • w j i) - g x))
  have hp := (tendsto_nhdsWithin_iff.mp ht).2
  refine ⟨fun i ↦ ∑ j ∈ Finset.range n, p j i,?_,?_⟩
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have he : ∑ _j ∈ Finset.range n, stepCost L C v * (1/n)^2 = stepCost L C v / n := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      field_simp
    rw [←he]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    have hl := prices (C:=C) hd ht (hw j hj'.le) (hw (j+1) hj')
      (hp.mono fun i hi ↦ hm i hi j hj')
    rw [price_line,Nat.cast_add,Nat.cast_one,
      show (j+1:ℝ)/n-j/n = 1/n by ring] at hl
    exact hl
  filter_upwards [hp] with i hi
  let F := fun j ↦ Remainder f (g x) x L (t i) (w j i)
  have he : Remainder f (g x) x L (t i) (a i) =
      ∑ j ∈ Finset.range n, (F (j+1)-F j) := by
    rw [Finset.sum_range_sub]
    simp [F,h₀,hₙ,Remainder]
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj ↦ step_bound h hi (hm i hi j (Finset.mem_range.mp hj)) L)

end Sums

end RobustWave
