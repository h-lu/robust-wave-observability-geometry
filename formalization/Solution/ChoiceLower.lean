module

public import Solution.ChoiceSites

/-! §6, Step 3. The time component is eliminated exactly. On its kernel the Lorentz form is a positive definite spatial norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
variable {S : Set (Flat d)} {F : Flat d → (I → ℝ) → Reading d} {μ c : ℝ}

namespace Reading
variable {w : Reading d} {δ : ℝ}

theorem split (hδ : 0 ≤ δ) (h : w.size ≤ δ^2) :
    |w.v| ≤ δ ∧ |w.Q| ≤ δ ∧ |w.S| ≤ δ ∧ |w.Z| ≤ δ := by
  unfold size at h
  have hu (x : ℝ) (hx : x^2 ≤ δ^2) : |x| ≤ δ := by
    exact le_of_sq_le_sq (by simpa) hδ
  have h₁ := sq_nonneg w.v
  have h₂ := sq_nonneg w.Q
  have h₃ := sq_nonneg w.S
  have h₄ := sq_nonneg w.Z
  exact ⟨hu _ (by linarith),hu _ (by linarith),hu _ (by linarith),hu _ (by linarith)⟩

theorem time_large (hr : 0 < r) (h : r < ‖w.row‖) (hv : |w.v| ≤ r)
    (hq : |w.Q| ≤ r^2/4) : r/2 ≤ |w.p.1| := by
  rw [Prod.norm_def,Real.norm_eq_abs] at h
  have hp : r < ‖w.p‖ := (lt_max_iff.mp h).resolve_left hv.not_gt
  rw [Prod.norm_def] at hp
  rcases lt_max_iff.mp hp with h|h
  · rw [Real.norm_eq_abs] at h; linarith
  · unfold Q at hq
    rw [form_self] at hq
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    nlinarith [(abs_le.mp hq).2]

theorem res_bound (hτ : 0 < τ) (hb : (1+L)^2*δ ≤ τ^2)
    (hz : (w.residual c).1 = 0) (hc : |c| ≤ L) (hq : |w.Q| ≤ δ)
    (hs : |w.S| ≤ δ) (hz' : |w.Z| ≤ δ) :
    ‖w.residual c‖ ≤ τ := by
  have he := w.residual_sq c
  rw [form_self,hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  rw [Prod.norm_def,hz,norm_zero,max_eq_right (norm_nonneg _)]
  apply le_of_sq_le_sq _ hτ.le
  rw [he]
  have hl := (abs_nonneg c).trans hc
  have h₁ := (le_abs_self (-(2*c*w.S))).trans (show |-(2*c*w.S)| ≤ 2*L*δ by
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr)
  have h₂ : c^2*w.Q ≤ L^2*δ := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow]
    gcongr
  linarith [(abs_le.mp hz').2]

theorem detect (hk : 10 ≤ K) (hr : r ∈ Ioc 0 1) (hτ : τ ∈ Ioc 0 1)
    (hL : L = 4*K/r) (hδ : δ = (r*τ)^2/(4*(1+L)^2))
    (hq : ‖w.q‖ ≤ K) (hs : w.size ≤ δ^2) (h : r < ‖w.row‖) :
    ∃ c : ℝ, |c| ≤ L ∧ |w.v| ≤ τ ∧ |w.Q| ≤ τ ∧ ‖w.residual c‖ ≤ τ ∧
      2/L ≤ |w.p.1| := by
  have hp : 0 < K := by linarith
  have hr' := hr.1
  have ht' := hτ.1
  have hl : 0 < L := by rw [hL]; positivity
  have hδ' : 0 < δ := by rw [hδ]; positivity
  have hd : (1+L)^2*δ = (r*τ)^2/4 := by rw [hδ]; field_simp
  have hd' : δ ≤ (1+L)^2*δ := le_mul_of_one_le_left hδ'.le (by nlinarith)
  have hd₁ : δ ≤ r^2/4 := hd'.trans (by rw [hd,mul_pow]; nlinarith [mul_le_of_le_one_right (sq_nonneg r) (show τ^2 ≤ 1 by nlinarith [hτ.2])])
  have hd₂ : (1+L)^2*δ ≤ τ^2 := by
    rw [hd,mul_pow]
    nlinarith [mul_le_of_le_one_left (sq_nonneg τ) (show r^2 ≤ 1 by nlinarith [hr.2])]
  have he : δ ≤ τ := (hd'.trans hd₂).trans (by nlinarith [hτ.2])
  obtain ⟨hv,hQ,hS,hZ⟩ := split hδ'.le hs
  have hu := time_large hr' h (hv.trans (hd₁.trans (by nlinarith [hr.2]))) (hQ.trans hd₁)
  have hpos : 0 < |w.p.1| := by linarith
  let c := w.q.1 / w.p.1
  have hc : |c| ≤ L := by
    unfold c
    rw [abs_div,div_le_iff₀ hpos]
    have ha : |w.q.1| ≤ K := by rw [← Real.norm_eq_abs]; exact (norm_fst_le w.q).trans hq
    apply ha.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hu hl.le)
    rw [hL]; field_simp; linarith
  have hz : (w.residual c).1 = 0 := by
    simp only [residual,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,c,
      div_mul_cancel₀ _ (abs_pos.mp hpos),sub_self]
  refine ⟨c,hc,hv.trans he,hQ.trans he,res_bound ht' hd₂ hz hc hQ hS hZ,?_⟩
  apply le_trans _ hu
  rw [hL]; field_simp; linarith
end Reading

end Select

end RobustWave
