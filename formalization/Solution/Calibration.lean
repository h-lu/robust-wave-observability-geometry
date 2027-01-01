module

public import Solution.PeriodicTrial

/-! Rounding the cubic frequency parameter. Both signed-band inequalities hold for every sufficiently large real M, with an explicit lower comparison for the square of the retained integer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Trial
open Real
variable {A L θ M : ℝ}
def index (A M : ℝ) := ⌊(M/A)^(1/3:ℝ)⌋₊

theorem root_tendsto (hA : 0 < A) : Tendsto (fun M : ℝ ↦ (M/A)^(1/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp (tendsto_id.atTop_div_const hA)

theorem index_tendsto (hA : 0 < A) : Tendsto (index A) atTop atTop :=
  tendsto_nat_floor_atTop.comp (root_tendsto hA)

theorem calibration (hA : 0 < A) (hL : θ*A < L) :
    ∀ᶠ M : ℝ in atTop, θ*M ≤ L*(index A M:ℝ)^3 ∧ A*(index A M:ℝ)^3 ≤ M ∧
      1/(2*A^(2/3:ℝ))*M^(2/3:ℝ) ≤ (index A M:ℝ)^2 := by
  have ht : Tendsto (fun M ↦ (index A M:ℝ)/(M/A)^(1/3:ℝ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (root_tendsto hA)
  have h₁ := ((ht.pow 3).const_mul L).eventually
    (lt_mem_nhds (show θ*A < L*1^3 by simpa))
  have h₂ := (ht.pow 2).eventually (lt_mem_nhds (show (1:ℝ)/2 < 1^2 by norm_num))
  filter_upwards [h₁,h₂,eventually_gt_atTop (0:ℝ)] with M h₁ h₂ hM
  let x := (M/A)^(1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have he : x^3 = M/A := by
    unfold x
    rw [← rpow_mul_natCast (by positivity : 0 ≤ M/A)]
    norm_num
  have hu : x^2 = M^(2/3:ℝ)/A^(2/3:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast (by positivity : 0 ≤ M/A),div_rpow hM.le hA.le]
    norm_num
  change θ*A < L*((index A M:ℝ)/x)^3 at h₁
  change 1/2 < ((index A M:ℝ)/x)^2 at h₂
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),he] at h₁
  rw [div_pow,lt_div_iff₀ (by positivity),hu] at h₂
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc, mul_div_cancel₀ _ hA.ne'] at h₁
    exact h₁.le
  · exact (le_div_iff₀' hA).mp ((pow_le_pow_left₀ (Nat.cast_nonneg _)
      (show (index A M:ℝ) ≤ x from Nat.floor_le hx.le) 3).trans_eq he)
  · exact le_trans (by exact le_of_eq (by ring)) h₂.le

theorem tolerance {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) :
    ∃ η ∈ Ioo (0:ℝ) (1/10), θ*(1+η) < 1-η := by
  refine ⟨(1-θ)/20,⟨by linarith [hθ.2],by linarith [hθ.1]⟩,?_⟩
  nlinarith [hθ.2]
end Trial

end RobustWave
