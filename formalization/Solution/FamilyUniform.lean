module

public import Solution.FiniteOrder

/-! The auxiliary torus conclusion for all sufficiently small positive parameters in one compact set. The constant precedes the parameter and all angles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer
variable {E : Type*} {A B : E → ℝ} {p q r s : ℤ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : E → ℝ} {u v : E} {f g : Field E} {K : Set E}
local notation "Sm" => ContDiff ℝ ∞
namespace Family
variable (P : Family E) {z : Point E}

theorem uniform (hK : IsCompact K) (hv : P.Valid K) (hc : P.Cut) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ z : Point E, z.1 ∈ K → 0 < P.ε z.1 →
      P.ε z.1 ≤ r → P.μ z.1 * P.inv z.1 = 1 →
      ContDiffAt ℝ ∞ P.wave z ∧ P.J.op P.wave z = P.potential z * P.wave z ∧
        |P.potential z - P.base z.1| ≤ M * P.ε z.1 := by
  obtain ⟨r,hr,h⟩ := P.finite_order hK hv hc
  obtain ⟨M,hM,h'⟩ := P.error_bound hK (pow_pos hr 2)
  refine ⟨min r 1,M,lt_min hr one_pos,hM,fun y hy he hs hi ↦ ?_⟩
  have hd := h y hy he (le_min_iff.mp hs).1
  have hn : P.C.D y ≠ 0 := (lt_of_lt_of_le (by positivity) hd).ne'
  refine ⟨P.regAt hn,P.eqn hi hn,?_⟩
  rw [potential,add_sub_cancel_left,abs_mul,abs_of_pos he,mul_comm M]
  exact mul_le_mul_of_nonneg_left (h' y hy he (le_min_iff.mp hs).2 hd) he.le

end Family

end Layer

end RobustWave
