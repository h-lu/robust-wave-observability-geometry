module

public import Solution.FamilyEquation

/-! Limits after normalization by a point-dependent scale. Positive powers of the layer parameter may be canceled only along admissible sequences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*}
    {w : E → E} {x : E} {z : ℕ → E} {a b c k l : E → ℝ}
    {A B C D F G L M N T : ℝ}
local notation "Sm" => ContDiff ℝ ∞

def Scaled (z : ℕ → E) (k a : E → ℝ) (A : ℝ) : Prop :=
  Tendsto (fun n ↦ a (z n) / k (z n)) atTop (𝓝 A)

namespace Scaled

theorem unique (ha : Scaled z k a A) (hb : Scaled z k a B) : A = B :=
  tendsto_nhds_unique ha hb

theorem change (ha : Scaled z k a A) (h : A = B) : Scaled z k a B := h ▸ ha

theorem cong (ha : Scaled z k a A) (h : b = a) : Scaled z k b A := h ▸ ha

theorem one : Scaled z 1 a A ↔ Tendsto (a ∘ z) atTop (𝓝 A) := by simp [Scaled,Function.comp_def]

theorem plain [NormedAddCommGroup E] [NormedSpace ℝ E] (hz : Tendsto z atTop (𝓝 x)) (ha : Sm a) : Scaled z 1 a (a x) :=
  one.mpr ((ha.continuous.tendsto _).comp hz)

theorem const (A : ℝ) : Scaled z 1 (fun _ ↦ A) A := one.mpr tendsto_const_nhds

theorem add (ha : Scaled z k a A) (hb : Scaled z k b B) : Scaled z k (a+b) (A+B) := by
  unfold Scaled at *
  simpa only [Pi.add_apply,add_div] using ha.add hb

theorem sub (ha : Scaled z k a A) (hb : Scaled z k b B) : Scaled z k (a-b) (A-B) := by
  unfold Scaled at *
  simpa only [Pi.sub_apply,sub_div] using ha.sub hb

theorem mul (ha : Scaled z k a A) (hb : Scaled z l b B) : Scaled z (k*l) (a*b) (A*B) := by
  unfold Scaled at *
  simpa only [Pi.mul_apply,div_mul_div_comm] using ha.mul hb

theorem left (ha : Scaled z k a A) (hb : Scaled z 1 b B) : Scaled z k (b*a) (B*A) := by
  simpa only [one_mul] using hb.mul ha

theorem right (ha : Scaled z k a A) (hb : Scaled z 1 b B) : Scaled z k (a*b) (A*B) := by
  simpa only [mul_one] using ha.mul hb

theorem right₀ (ha : Scaled z k a 0) (hb : Scaled z 1 b B) : Scaled z k (a*b) 0 :=
  (ha.right hb).change (zero_mul _)

theorem left₀ (ha : Scaled z k a 0) (hb : Scaled z 1 b B) : Scaled z k (b*a) 0 :=
  (ha.left hb).change (mul_zero _)

theorem add₀ (ha : Scaled z k a 0) (hb : Scaled z k b 0) : Scaled z k (a+b) 0 :=
  (ha.add hb).change (zero_add _)

theorem sub₀ (ha : Scaled z k a 0) (hb : Scaled z k b 0) : Scaled z k (a-b) 0 :=
  (ha.sub hb).change (sub_zero _)

theorem cancel (ha : Scaled z 1 a A) (hk : ∀ n, 0 < k (z n)) :
    Scaled z k (k*a) A := by
  apply (one.mp ha).congr'
  exact Eventually.of_forall fun n ↦ by simp [mul_div_cancel_left₀ _ (hk n).ne']

theorem rescale (ha : Scaled z k a A) (hb : Scaled z l k B) (hk : ∀ n, 0 < k (z n)) :
    Scaled z l a (A*B) := by
  unfold Scaled at *
  apply (ha.mul hb).congr'
  exact Eventually.of_forall fun n ↦ by
    dsimp only
    rw [div_mul_div_comm,mul_comm (k (z n)),mul_div_mul_right _ _ (hk n).ne']

theorem down (ha : Scaled z (k^2) a 0) (hb : Scaled z l k B)
    (hc : Scaled z 1 k C) (hk : ∀ n, 0 < k (z n)) : Scaled z l a 0 := by
  have he : Scaled z l (k^2) (B*C) := by rw [sq]; exact hb.right hc
  exact (ha.rescale he fun n ↦ pow_pos (hk n) 2).change (zero_mul _)

theorem divide (ha : Scaled z k (a*b) C) (hb : Scaled z 1 b B) (hn : B ≠ 0) :
    Scaled z k a (C/B) := by
  have ht := one.mp hb
  unfold Scaled at *
  apply (ha.div ht hn).congr'
  filter_upwards [ht.eventually_ne hn] with i hi
  simp only [Pi.div_apply,Function.comp_apply] at *
  rw [Pi.mul_apply,div_right_comm,mul_div_cancel_right₀ _ hi]

end Scaled

end Layer

end RobustWave
