module

public import Solution.VerticalDivision

/-! A strict second derivative yields a uniform one-sided bound with linear drift. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Vertical

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E × ℝ → ℝ} {s : ℝ}


theorem quadratic (hf : Sm f) (h : δ (0,1) (δ (0,1) f) (x,0) < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 (x,(0:ℝ)),
      f b ≤ f (b.1,0) + b.2 * δ (0,1) f (b.1,0) - c*b.2^2 := by
  obtain ⟨m,hm,hn⟩ := exists_between (div_neg_of_neg_of_pos h (show (0:ℝ) < 2 by norm_num))
  have hs : sec (sec f) (x,0) < m := by rw [sec_sec_zero hf]; exact hm
  refine ⟨-m,neg_pos.mpr hn,?_⟩
  filter_upwards [((sec_reg (sec_reg hf)).continuous.continuousAt.eventually
    (gt_mem_nhds hs))] with ⟨y,s⟩ hy
  change sec (sec f) (y,s) < m at hy
  have he := congr_arg (s * ·) (sec_eq (sec_reg hf) y s)
  dsimp only at he ⊢
  rw [sec_zero hf] at he
  linarith only [he,sec_eq hf y s,mul_le_mul_of_nonneg_left hy.le (sq_nonneg s)]

theorem line (hf : Sm f) (x : E) (s : ℝ) :
    HasDerivAt (fun t ↦ δ (0,1) f (x,t)) (δ (0,1) (δ (0,1) f) (x,s)) s :=
  last_deriv (δ_reg hf _) x s

end Rays.Vertical

end RobustWave
