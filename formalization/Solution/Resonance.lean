module

public import Solution.Harmonics
public import Mathlib.Algebra.Ring.Int.Parity

/-! The projection to pure harmonics can be matched polynomially. These identities do not require division by either cutoff, even when both coefficients coincide. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

namespace Synth
variable {f g : Field E}
theorem sub (hf : Synth A B f) (hg : Synth A B g) : Synth A B (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem twice (hf : Synth A B f) : Synth A B (2*f) := by
  rw [two_mul]; exact hf.add hf

theorem flip (hf : Synth A B f) : Synth B A (swap f) := by
  induction hf with
  | mixed p q hp hq ha => rw [swap_mode]; exact .mixed _ _ hq hp (by rwa [add_comm])
  | prod p q ha => rw [swap_mul,swap_mode,swap_lead]; exact .prod _ _ (by rwa [add_comm])
  | add _ _ hi hj => exact hi.add hj
  | neg _ hi => exact hi.neg
  | left _ hi => exact hi.right
  | right _ hi => exact hi.left

theorem shifts (A B : E → ℝ) (hp : Even (p+q)) :
    Synth A B (lift A * (mode (p-1) q + mode (p+1) q) +
      lift B * (mode p (q-1) + mode p (q+1))) := by
  rw [← lead_mode,mul_left_comm]
  exact (prod _ _ hp).twice

theorem exchange (A B : E → ℝ) :
    Synth A B (lift A * mode 0 1 + lift B * mode 1 0) := by
  have he := shifts (p := 1) (q := 1) A B (by norm_num)
  norm_num at he
  have hs := he.sub (((mixed (A := A) (B := B) 2 1 (by norm_num) (by norm_num)
    (by rw [Int.odd_iff]; decide)).left).add (mixed 1 2 (by norm_num) (by norm_num)
    (by rw [Int.odd_iff]; decide)).right)
  convert! hs using 1
  ring

theorem neighbors (A B : E → ℝ) {p : ℤ} (hp : 2 ≤ p) (he : Even p) :
    Synth A B (lift A * (mode (p-1) 0 + mode (p+1) 0)) := by
  have h := shifts (p := p) (q := 0) A B (by simpa)
  rw [zero_sub,zero_add] at h
  rw [← add_sub_cancel_right (lift A * (mode (p-1) 0 + mode (p+1) 0))
    (lift B * (mode p (-1) + mode p 1))]
  refine h.sub (.right (.add (.mixed _ _ (by omega) (by norm_num) ?_)
      (.mixed _ _ (by omega) (by norm_num) ?_)))
  all_goals rw [Int.even_iff] at he; rw [Int.odd_iff]; omega

theorem pure_other (A B : E → ℝ) {p : ℤ} (hp : 3 ≤ p) (he : Odd p) :
    Synth A B (lift B * mode p 0) := by
  rw [Int.odd_iff] at he
  have h := shifts (p := p) (q := 1) A B (by rw [Int.even_iff]; omega)
  norm_num at h
  have h1 : Synth A B (lift A * (mode (p-1) 1 + mode (p+1) 1) + lift B * mode p 2) := by
    refine .add (.left (.add (.mixed _ _ (by omega) (by norm_num) ?_)
      (.mixed _ _ (by omega) (by norm_num) ?_))) (.right (.mixed _ _ (by omega) (by norm_num) ?_))
    all_goals rw [Int.odd_iff]; omega
  convert! h.sub h1 using 1
  ring
end Synth

end Layer

end RobustWave
