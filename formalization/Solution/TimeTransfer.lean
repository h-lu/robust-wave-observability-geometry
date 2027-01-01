module

public import Solution.TangentParameters

/-! Temporal comparison with actual derivatives, radius zero included in the test. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Profile

open Real
variable {a b c d e f g h i j k l m n q r s t u v w x y z : ℝ}
    {A B C D E F G H K L M N P Q R S T U V W Z : ℝ}


abbrev TimeCost := ℝ × ℝ → ℝ

def Transfers (τ : TimeCost) (C t s : ℝ) :=
  ∀ R ≥ (0:ℝ), R^2/2+τ (t,s) = 0 → ∀ a ∈ J 1, fderiv ℝ τ (t,s) (1,0) = R*a →
    0 < R ∧ ∃ b z l, z ≠ 0 ∧ b^2+z^2=1 ∧ fderiv ℝ τ (t,s) (0,1) = -R*b ∧
      (b-l*a)^2 + fderiv ℝ (fderiv ℝ τ) (t,s) (l,1) (l,1) +
      (z-l*side a)^2 + C*R^2*((l*side a)^2+z^2) < 0

variable {τ φ : TimeCost}

theorem Transfers.of_eq (h : Transfers τ C t s) (he : φ =ᶠ[𝓝 (t,s)] τ) :
    Transfers φ C t s := by
  unfold Transfers
  rw [he.eq_of_nhds,he.fderiv_eq,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
  exact h

namespace Axes
variable {P : Axes}

theorem Valid.transfers (h : P.Valid C s) (hp : P.Smooth) (t : ℝ) :
    Transfers P.cost C t s := by
  intro R hr hz a ha ht
  rw [h.df_in hp] at ht
  have hz' : R^2 + P.Q s*(t-P.f s)^2 = P.w s^2 := by
    dsimp [cost] at hz
    linarith
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.recover ha hr hz' ht
  obtain ⟨z,l,hz,hz',hi⟩ := (h.tests a ha).optimal h.Epos h.Elt ha
  refine ⟨h₀,_,z,l,hz,hz',?_,?_⟩
  · rw [h.df_out hp,h₃,h.rate_eq ha,h₁]
  rw [h.cost_curve hp,h₃,h.curve_eq,h₂]
  exact hi

theorem Valid.width_bound (h : P.Valid C s) (hz : P.cost (t,s) ≤ 0) :
    (t-P.f s)^2 ≤ P.H s^2*(1-P.E s) := by
  apply le_of_mul_le_mul_left _ h.qpos
  rw [mul_left_comm,show P.Q s*(1-P.E s) = P.E s from
    div_mul_cancel₀ _ (sub_pos.mpr h.Elt).ne',←h.width]
  dsimp [cost] at hz
  linarith

theorem Valid.displacement (h : P.Valid C s) (hz : P.cost (t,s) ≤ 0) :
    |t-P.f s| ≤ P.H s := by
  have hi := (h.width_bound hz).trans (mul_le_of_le_one_right (sq_nonneg _)
    (sub_le_self _ h.Epos.le))
  exact (sq_le_sq₀ (abs_nonneg _) h.Hpos.le).mp ((sq_abs _).trans_le hi)

theorem Valid.lower (h : P.Valid C s) (t : ℝ) : -(P.w s^2)/2 ≤ P.cost (t,s) := by
  dsimp [cost]
  linarith only [mul_nonneg h.qpos.le (sq_nonneg (t-P.f s))]

end Axes

end Profile

end RobustWave
