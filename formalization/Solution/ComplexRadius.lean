module

public import Solution.MassKernel
public import Mathlib.Analysis.Complex.SqrtDeriv

/-! Complex time translation in the interior. The radial variable stays in the right half-plane on the full real spacetime, and the real part has an exact Gaussian comparison identity. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
namespace Kernel
open Real
variable {d k j : ℕ} {y z : ℂ} {s t r a b N : ℝ} {p x : Vec d}
variable {T : ℝ} {w u : ℝ × Vec d}

def clock (T t : ℝ) := (T : ℂ) + t * Complex.I
def squared (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :=
  clock T w.1 ^ 2 + (‖w.2-p‖^2 : ℝ)
def distC (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :=
  Complex.sqrt (squared p T w)

theorem real_part (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :
    (squared p T w).re = T^2-w.1^2+‖w.2-p‖^2 := by
  simp [squared,clock,pow_two]

theorem imag_part (p : Vec d) (T : ℝ) (w : ℝ × Vec d) :
    (squared p T w).im = 2*T*w.1 := by
  simp [squared,clock,pow_two]
  ring

theorem slit (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) : squared p T w ∈ Complex.slitPlane := by
  change 0 < (squared p T w).re ∨ (squared p T w).im ≠ 0
  rw [real_part,imag_part]
  by_cases h : w.1 = 0
  · left; rw [h]; nlinarith [sq_pos_of_pos hT]
  · exact .inr (by positivity)

theorem square (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    distC p T w ^ 2 = squared p T w := by
  rw [distC,Complex.sqrt,sq,← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero (slit p hT w))]
  norm_num

theorem distC_pos (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    0 < (distC p T w).re := by
  rw [distC,Complex.sqrt,Complex.cpow_inv_two_re,sqrt_pos]
  have hh := slit p hT w
  rcases hh with hh|hh
  · positivity
  · have he := Complex.sq_norm_sub_sq_re (squared p T w)
    have hq := sq_pos_of_ne_zero hh
    have ht : -(squared p T w).re < ‖squared p T w‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)
    linarith

theorem ne (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) : distC p T w ≠ 0 :=
  fun h ↦ by simpa [h] using distC_pos p hT w

theorem squared_reg (p : Vec d) (T : ℝ) : ContDiff ℝ ∞ (squared p T) := by
  have hh : ContDiff ℝ ∞ (fun w : ℝ × Vec d ↦ ‖w.2-p‖^2) :=
    (contDiff_snd.sub contDiff_const).norm_sq ℝ
  exact ((contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    contDiff_const)).pow 2).add (Complex.ofRealCLM.contDiff.comp hh)

theorem distC_reg (p : Vec d) (hT : 0 < T) : ContDiff ℝ ∞ (distC p T) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hh := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds (slit p hT w))
  exact (hh.contDiffAt.restrict_scalars ℝ).comp w (squared_reg p T).contDiffAt

theorem eq_re (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    (distC p T w).re^2 - (distC p T w).im^2 = T^2-w.1^2+‖w.2-p‖^2 := by
  rw [← real_part,← square p hT]
  simp [pow_two]

theorem eq_im (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    (distC p T w).re * (distC p T w).im = T*w.1 := by
  have h := imag_part p T w
  rw [← square p hT] at h
  simp only [sq,Complex.mul_im] at h
  linarith

theorem factor_eq (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    ((distC p T w).re^2-T^2) * ((distC p T w).re^2+w.1^2) =
      (distC p T w).re^2 * ‖w.2-p‖^2 := by
  linear_combination (distC p T w).re^2 * eq_re p hT w +
    ((distC p T w).re*(distC p T w).im+T*w.1)*eq_im p hT w

theorem distC_ge (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) : T ≤ (distC p T w).re := by
  have hp := distC_pos p hT w
  have hs : 0 ≤ (distC p T w).re^2-T^2 := nonneg_of_mul_nonneg_left
    (b := (distC p T w).re^2+w.1^2) (by rw [factor_eq p hT w]; positivity) (by positivity)
  nlinarith

theorem imag_le (p : Vec d) (hT : 0 < T) (w : ℝ × Vec d) :
    |(distC p T w).im| ≤ |w.1| := by
  apply le_of_mul_le_mul_left _ (distC_pos p hT w)
  conv_lhs => rw [← abs_of_pos (distC_pos p hT w),← abs_mul,eq_im p hT w,abs_mul,abs_of_pos hT]
  exact mul_le_mul_of_nonneg_right (distC_ge p hT w) (abs_nonneg _)

end Kernel
end StarFront

end RobustWave
