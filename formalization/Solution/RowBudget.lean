module

public import Solution.RoundingRadius

/-! One coefficient bound for the two types of transitions. The estimate tracks the first diagonal offsets separately from rounding. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞

open Layer.Table
variable {a : Row} {L : Symbol} {w k l P s r ρ c M η A B K G : ℝ}
  {x y : Cyl} {p q : Tone} {u v : Cyl → ℝ}
variable {e μ R d : ℝ}

variable {U V Y Z m n t b X : ℝ}


def capacity (c : ℝ) := 2*budget c + 6*(budget c)^2 + 2 + c^2

theorem capacity_bounds (hc : 1 ≤ c) :
    c ≤ capacity c ∧ 2*budget c ≤ capacity c ∧
      6*(budget c)^2+1 ≤ capacity c ∧ c^2 ≤ capacity c := by
  have h := budget_ge (by linarith : 0 ≤ c)
  unfold capacity
  have h₁ := sq_nonneg c
  have h₂ := sq_nonneg (budget c)
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Nearby.offset {u : ℝ} (hp : Nearby R K c Z X Y p) (hq : Nearby R K c Z U V q)
    (hz : Z ≤ 1) (he : 0 < e) (h : X*U-Y*V = μ*b+u*e) :
    |shiftPair R K e μ b p q-u| ≤ 6*c^2*Z/e := by
  have hr := hp.pair_error hq hz
  rw [h] at hr
  rw [shiftPair,div_sub' he.ne',abs_div,abs_of_pos he]
  rw [sub_sub,mul_comm e u]
  exact div_le_div_of_nonneg_right hr he.le

theorem offset_bound {b u : ℝ} (h : |b-u| ≤ 6*(budget c)^2*Z/e)
    (hc : 1 ≤ c) (he : 0 < e) (hz : Z ≤ e) (hu : |u| ≤ 1) :
    |b| ≤ capacity c := by
  have h₁ := (div_le_iff₀ he).mpr (mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ 6*(budget c)^2))
  have hb : |b| ≤ |b-u| + |u| := by simpa only [sub_add_cancel] using abs_add_le (b-u) u
  exact hb.trans ((add_le_add (h.trans h₁) hu).trans (capacity_bounds hc).2.2.1)

theorem bound_row (L : Symbol) (hc : 0 ≤ c) (h0 : |e| ≤ c) (hk : |p.k/K| ≤ c)
    (hl : |(q.k-p.k)/(K*e)| ≤ c) (hm : |μ| ≤ c) (hi : |μ⁻¹| ≤ c)
    (hp : |p.m/(K*R)| ≤ c) (hq : |q.m/(K*R)| ≤ c)
    (hg : |shiftPair R K e μ L.diag p p| ≤ c) (ht : |shiftPair R K e μ L.cross p q| ≤ c)
    (hy : |shiftPair R K e μ L.diag q q| ≤ c) (hw : |d*w/(R*e)| ≤ c) :
    ‖row L R d w K e μ p q‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact h0
  · exact hk
  · exact hl
  · exact hm
  · exact hi
  · exact hp
  · exact hq
  · exact hg
  · exact ht
  · exact hy
  · exact hw

end Layers

end RobustWave
