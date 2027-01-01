module

public import Solution.RealOscillator

/-! Exact cancellation along a finite sequence of real transport equations, with trace retained. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}


variable {A : ℕ → Site d → ℝ} {η ε : ℝ}

def series (A : ℕ → Site d → ℝ) (f : Site d → ℝ) (l q η : ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), η^j • (A j * tone l q j f)

theorem series_zero (A : ℕ → Site d → ℝ) (f : Site d → ℝ) (l q η : ℝ) :
    series A f l q η 0 = A 0 * tone l q 0 f := by
  simp [series]

theorem series_succ (A : ℕ → Site d → ℝ) (f : Site d → ℝ) (l q η : ℝ) (m : ℕ) :
    series A f l q η (m+1) = series A f l q η m + η^(m+1) • (A (m+1) * tone l q (m+1) f) :=
  Finset.sum_range_succ _ _

theorem series_reg (hA : ∀ j, Sm (A j)) (hf : Sm f) (l q η : ℝ) (m : ℕ) :
    Sm (series A f l q η m) := by
  induction m with
  | zero => rw [series_zero]; exact (hA _).mul (tone_reg hf _ _ _)
  | succ m ih =>
    rw [series_succ]
    exact ih.add (contDiff_const.smul ((hA _).mul (tone_reg hf _ _ _)))

theorem series_tr (hA : ∀ j, A (j+1) z = 0) (f : Site d → ℝ) (l q η : ℝ) (m : ℕ) :
    series A f l q η m z = A 0 z * tone l q 0 f z := by
  induction m with
  | zero => rw [series_zero]; rfl
  | succ m ih => simp only [series_succ,Pi.add_apply,ih,Pi.smul_apply,Pi.mul_apply,hA,zero_mul,smul_zero,
      add_zero]

theorem series_defect (hf : Sm f) (hA : ∀ j, Sm (A j)) (he : P.form f f z = 0)
    (h₀ : P.transport f (A 0) z = 0)
    (h : ∀ j, P.transport f (A (j+1)) z = ε^2 * P.defect V (A j) z)
    (hc : η*l*ε^2 = 1) (q : ℝ) (m : ℕ) :
    P.defect V (series A f l q η m) z =
      η^m * tone l q m f z * P.defect V (A m) z := by
  induction m with
  | zero =>
    rw [series_zero,Operator.apply_tone hf (hA _) he,h₀]
    ring
  | succ m ih =>
    have hs : Sm (A (m+1) * tone l q (m+1) f) := (hA _).mul (tone_reg hf _ _ _)
    rw [series_succ,P.add (series_reg hA hf _ _ _ _) (show Sm (η^(m+1) • _) from contDiff_const.smul hs),
      P.scale hs,ih,Operator.apply_tone hf (hA _) he,h,tone_two,Pi.neg_apply,pow_succ]
    linear_combination -(η^m * tone l q m f z * P.defect V (A m) z) * hc

end Rays.Waves

end RobustWave
