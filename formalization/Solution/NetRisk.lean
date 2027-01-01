module

public import Solution.PointRisk

/-! Eliminating the mesh size against the extra power in the pointwise volume estimate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {n : ℕ} {A B μ : ℝ}

def tariff (n : ℕ) (K A B : ℝ) := (3*K*A)^n * Real.exp 2 * B^(n+1)
def charge (n : ℕ) (K A B : ℝ) := (1 + tariff n K A B + 4*K^2)

theorem charge_pos (n : ℕ) (hk : 10 ≤ K) (ha : 1 ≤ A) (hb : 0 < B) :
    0 < charge n K A B := by
  have : 0 < K := by linarith
  have : 0 < A := by linarith
  unfold charge tariff; positivity

theorem budget (hk : 10 ≤ K) (ha : 1 ≤ A) (hb : 0 < B) (hμ : μ ∈ Ioc 0 1)
    (ht : τ = μ / charge n K A B) :
    0 < τ ∧ τ ≤ 1 ∧ 4*τ ≤ (1/K)^2 ∧ tariff n K A B * τ ≤ μ := by
  have hp := charge_pos n hk ha hb
  have he : charge n K A B * τ = μ := by rw [ht,mul_div_cancel₀ _ hp.ne']
  have h : 0 < τ := ht.symm ▸ div_pos hμ.1 hp
  have hk' : 0 < K := by linarith
  have ha' : 0 < A := by linarith
  have hn : 0 ≤ tariff n K A B := by unfold tariff; positivity
  have hl : charge n K A B * τ ≤ 1 := he.trans_le hμ.2
  unfold charge at he hl
  have h₄ := mul_nonneg (sq_nonneg K) h.le
  have hr := mul_nonneg hn h.le
  refine ⟨h,by linarith,?_,by linarith⟩
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  linarith

theorem risk_net (hS : S ⊆ closedBall 0 K) (hk : 10 ≤ K) (ha : 1 ≤ A)
    (hb : 0 < B) (hμ : μ ∈ Ioc 0 1)
    (ht : τ = μ / charge (finrank ℝ E) K A B)
    {D : Set (I → ℝ)} {U : E → Set (I → ℝ)}
    (hD : ∀ u ∈ D, ∃ x ∈ S, ∀ y ∈ S, dist x y ≤ τ / A → u ∈ U y)
    (hU : ∀ y ∈ S, risk (U y) ≤ exp 2 * (B*τ)^(finrank ℝ E+1)) :
    risk D ≤ μ := by
  obtain ⟨hp,hq,_,hm⟩ := budget hk ha hb hμ ht
  have ha' : 0 < A := by linarith
  have hk' : 0 < K := by linarith
  obtain ⟨T,hT,hc⟩ := mesh hS (div_pos hp ha')
    ((div_le_self hp.le ha).trans (by linarith))
  have hs : D ⊆ ⋃ y ∈ T, U y := by
    intro u hu
    obtain ⟨x,hx,he⟩ := hD u hu
    obtain ⟨y,hy,hy'⟩ := hT.2.2 x hx
    exact mem_iUnion₂.mpr ⟨y,hy,he y (hT.1 hy) hy'⟩
  apply (risk_mono hs).trans
  apply (risk_finset T U).trans
  apply (Finset.sum_le_sum (s := T) fun y hy ↦ hU y (hT.1 hy)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  apply le_trans _ hm
  unfold tariff
  rw [div_div_eq_mul_div,div_pow,pow_succ (B*τ),mul_pow]
  apply le_of_eq
  field_simp
  rw [mul_pow,pow_succ]; ring

end Select

end RobustWave
