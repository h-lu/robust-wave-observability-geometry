module

public import Solution.MassSequence
public import Solution.FiniteMesh

/-! A polynomial mesh of time launches and elementary comparisons of scales. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Real Rays Select
variable {p : Fuel} {α β a c b N : ℝ} {j k : ℕ}


theorem large_pow (h : 0 < α) (c : ℝ) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, c*N^k ≤ exp (α*N) := by
  have hh : Tendsto (fun N : ℝ ↦ c*(N^k*exp (-α*N))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) α h).const_mul c
  filter_upwards [hh.eventually_lt_const zero_lt_one] with N hn
  rw [neg_mul,exp_neg,←mul_assoc,←div_eq_mul_inv,div_lt_one (exp_pos _)] at hn
  exact hn.le

theorem Rung.high (h : Rung j α N p) : N ≤ p.μ :=
  (le_abs_self _).trans (h.mass ▸ p.carrier)
theorem Rung.one (h : Rung j α N p) : 1 ≤ N := h.mass ▸ p.cost.trans p.amplifies

theorem Rung.fine (h : Rung j α N p) {δ : ℝ} (hd : 0 < δ) (hb : δ⁻¹ ≤ N) :
    length p ≠ 0 ∧ |length p| ≤ δ ∧ |p.N * length p| ≤ δ := by
  have hm := p.pos
  have ht : 0 ≤ p.N := (p.lpos.trans_le p.amplifies).le
  have hh := (inv_anti₀ (inv_pos.mpr hd) (hb.trans h.high))
  rw [inv_inv] at hh
  unfold length
  rw [abs_of_pos (by positivity),abs_of_nonneg (by positivity)]
  refine ⟨by positivity,(inv_anti₀ hm (le_self_pow₀ p.one (by decide))).trans hh,?_⟩
  rw [h.mass]
  apply (mul_le_mul_of_nonneg_right h.high (by positivity : 0 ≤ (p.μ^2)⁻¹)).trans
  simpa [show p.μ*(p.μ^2)⁻¹ = p.μ⁻¹ by field_simp] using hh

theorem clock_mesh (hb : 0 < b) (hn : 1 ≤ N) :
    ∃ U : Finset ℝ, Mesh (J b) (N^8)⁻¹ U ∧ (U.card:ℝ) ≤ 3*(b+1)*N^8 := by
  have hp := zero_lt_one.trans_le hn
  have hh : (N^8)⁻¹ ≤ b+1 :=
    (inv_le_one_of_one_le₀ (one_le_pow₀ hn)).trans (by linarith)
  have hS : J b ⊆ Metric.closedBall 0 (b+1) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans (by linarith)
  obtain ⟨U,hu,hc⟩ := Select.mesh hS (by positivity) hh
  exact ⟨U,hu,by simpa only [Module.finrank_self,pow_one,div_inv_eq_mul] using hc⟩

end Recovery.Compass.Plan

end RobustWave
