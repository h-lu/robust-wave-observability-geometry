module

public import Solution.SumEnvelope

/-! Coercive comparison after regularization. The penalty can be chosen after the requested Hessian error. -/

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

variable {A R H Q : Bi E} {δ : ℝ}

def scale (H : Bi E) (δ : ℝ) := 1+‖H‖+‖H‖^2/δ

theorem scale_pos (H : Bi E) (hd : 0 < δ) : 0 < scale H δ := by
  unfold scale
  positivity

theorem cross_bound (H : Bi E) (hd : 0 < δ) (x y : E) :
    H (x+y) (x+y) - scale H δ * ‖y‖^2 ≤ H x x + δ*‖x‖^2 - ‖y‖^2 := by
  have h₁ : H x y ≤ ‖H‖ * ‖x‖ * ‖y‖ := (le_abs_self _).trans (H.le_opNorm₂ x y)
  have h₂ : H y x ≤ ‖H‖ * ‖y‖ * ‖x‖ := (le_abs_self _).trans (H.le_opNorm₂ y x)
  have hm : 0 ≤ δ*‖x‖^2 - 2*‖H‖*‖x‖*‖y‖ + ‖H‖^2/δ*‖y‖^2 := by
    field_simp
    nlinarith [sq_nonneg (δ*‖x‖ - ‖H‖*‖y‖)]
  simp only [scale,map_add,add_apply]
  linarith [sq_bound H y]

structure Model (S : Set E) (p : E →L[ℝ] ℝ) (H Q : Bi E) (δ : ℝ) : Prop where
  compact : IsCompact S
  zero : 0 ∈ S
  positive : 0 < δ
  bound : ∀ z ∈ S, -p z ≤ H z z
  coercive : ∀ x, ‖x‖^2 ≤ Q x x

namespace Model
variable (h : Model S p H Q δ)
include h

theorem upper (x : E) {z : E} (hz : z ∈ S) :
    entry p (scale H δ • Q) x z - (H+(2*δ) • Q) x x ≤
      -δ*‖x‖^2 - ‖z-x‖^2 := by
  have hh := cross_bound H h.positive x (z-x)
  rw [add_sub_cancel] at hh
  have h₁ := mul_le_mul_of_nonneg_left (h.coercive (z-x)) (scale_pos H h.positive).le
  have h₂ := mul_le_mul_of_nonneg_left (h.coercive x) h.positive.le
  simp only [entry,add_apply,smul_apply,smul_eq_mul]
  linarith [h.bound z hz]

theorem strict (x : E) : tilted S p (scale H δ • Q) (H+(2*δ) • Q) x ≤ -δ*‖x‖^2 := by
  obtain ⟨z,hz,he⟩ := env_max h.compact h.zero p (scale H δ • Q) x
  rw [tilted,he]
  exact (h.upper x hz).trans (sub_le_self _ (sq_nonneg _))

theorem origin : tilted S p (scale H δ • Q) (H+(2*δ) • Q) 0 = 0 := by
  refine le_antisymm (by simpa using h.strict 0) ?_
  have h₀ := env_ge h.compact h.zero p (scale H δ • Q) 0
  simpa [entry,tilted] using h₀

theorem location (hr : 0 < r) (hx : ‖x‖ ≤ r) (hq : ‖q‖ ≤ r)
    (ha : Above (tilted S p (scale H δ • Q) (H+(2*δ) • Q)) x q)
    {z : E} (hz : z ∈ S)
    (he : env S p (scale H δ • Q) x = entry p (scale H δ • Q) x z) :
    ‖z‖ ≤ 2*r := by
  have hh := ha 0
  rw [h.origin,zero_sub,zero_sub,map_neg,tilted,he] at hh
  have hn : -q x ≤ r*r :=
    (neg_le_abs _).trans ((q.le_opNorm x).trans
      (mul_le_mul hq hx (norm_nonneg _) hr.le))
  have hu := h.upper x hz
  have hd := mul_nonneg h.positive.le (sq_nonneg ‖x‖)
  have hy : ‖z-x‖ ≤ r := by nlinarith
  linarith [norm_le_norm_sub_add z x]
end Model

end Sums

end RobustWave
