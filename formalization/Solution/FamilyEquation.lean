module

public import Solution.LayerFamily

/-! Recombine the angular equations, remove the residual, and bound the potential on compact sets satisfying the finite order estimate. -/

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

theorem op_relation (hi : P.μ z.1 * P.inv z.1 = 1) (f : Field E) :
    P.J.op f z = (P.base z.1 - P.ε z.1 * δ P.dir P.b z.1) * f z +
      P.μ z.1 * (P.L.op f z + P.ε z.1 * P.R.op f z) := by
  simp only [J,R,Frame.op,Frame.principal,Symbol.op,Perturbation.op,
    Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,δ_lift P.sb,lift,slow,g,m,l,base]
  linear_combination
    -P.ε z.1 * (P.ε z.1 * δ₂ (P.dir,0,0) (P.dir,0,0) f z -
      2 * P.b z.1 * δ (P.dir,0,0) f z + P.g₁ z.1 * δ₂ angX angX f z +
      2 * P.m₁ z.1 * δ₂ angX angY f z + P.l₁ z.1 * δ₂ angY angY f z) * hi

theorem pre_eq (hi : P.μ z.1 * P.inv z.1 = 1) :
    P.J.op P.h z = (P.base z.1 + P.ε z.1 * P.v z) * P.h z - P.ε z.1 ^ 81 * (2 * P.F z) := by
  have he : P.L.op P.h z + P.ε z.1 * P.R.op P.h z - P.ε z.1 * P.H.v z * P.h z =
      P.ε z.1 ^ 81 * P.H.f z := congrFun P.H.identity z
  rw [P.op_relation hi,eq_add_of_sub_eq he]
  simp only [v,F,Pi.mul_apply,lift]
  ring

theorem eqn (hi : P.μ z.1 * P.inv z.1 = 1) (hd : P.C.D z ≠ 0) :
    P.J.op P.wave z = P.potential z * P.wave z := by
  have h : P.potential z = P.base z.1 + P.ε z.1 * P.v z + P.ε z.1^81 * P.J.price P.C z := by
    unfold potential error
    ring
  rw [h]
  exact P.J.exact_eq P.sh P.sf hd (P.pre_eq hi)

theorem regAt (hd : P.C.D z ≠ 0) : ContDiffAt ℝ ∞ P.wave z := P.J.fixed_reg _ hd

theorem error_bound (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Point E, z.1 ∈ K → 0 < P.ε z.1 → P.ε z.1 ≤ 1 →
      c * P.ε z.1^4 ≤ P.C.D z → |P.error z| ≤ M := by
  obtain ⟨M,hM⟩ := (cell_compact hK).exists_bound_of_continuousOn P.sv.continuous.continuousOn
  obtain ⟨N,hN,h⟩ := (P.J.price_count P.C).compact_bound (cell_compact hK) hc
    (show 4 * 8 ≤ 80 by decide)
  refine ⟨max M 0 + N,by positivity,?_⟩
  intro y hy he he' hd
  obtain ⟨p,q,hz⟩ := shift_cell hy
  have hz' : (y - shift p q).1 = y.1 := by simp [shift]
  obtain ⟨hD,_,hE⟩ := P.periods p q
  rw [← hE.sub_eq y,error,hz']
  refine (abs_add_le _ _).trans (add_le_add ?_ (h _ hz _ he he' (by rwa [hD.sub_eq])))
  rw [← Real.norm_eq_abs]
  exact (hM _ hz).trans (le_max_left _ _)

end Family

end Layer

end RobustWave
