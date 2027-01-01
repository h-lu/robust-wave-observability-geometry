module

public import Solution.TailFormula

/-! Bounds for the tail with polynomial frequency dependence before inserting the accumulated exponential decrease. -/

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

variable {χ : ℝ → ℝ} {T D L₀ : ℝ}


def coefCap (M L : ℝ) := M^2 + M^2/L^2 + M^2 + 1
def cost (M L D : ℝ) := D + 2*M*D + coefCap M L

theorem coef_pos (M L : ℝ) : 0 < coefCap M L := by unfold coefCap; positivity

theorem cost_pos (hM : 0 ≤ M) (hD : 1 ≤ D) (L : ℝ) : 0 < cost M L D := by
  have h := coef_pos M L
  unfold cost
  positivity

theorem Controlled.coeff (hp : Controlled p (M*T)) (hL : 0 < L₀) (hr : L₀ ≤ r)
    (ha : |A| ≤ T^2) : |tailCoef p r A| ≤ coefCap M L₀ * T^2 := by
  have h0 : 0 ≤ M*T := hp.nonneg.trans hp.rate
  have h₁ : p.k^2 ≤ (M*T)^2 := by gcongr; exact hp.nonneg; exact hp.rate
  have h₂ : p.m^2 ≤ (M*T)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp.angle 2
  have h₃ : p.τ^2 ≤ (M*T)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp.time 2
  have h₄ : p.m^2/r^2 ≤ (M*T)^2/L₀^2 := by gcongr
  unfold tailCoef
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)) ha).trans ?_)
  rw [abs_of_nonneg (sq_nonneg p.k),abs_of_nonneg (sq_nonneg p.τ),
    abs_of_nonneg (by positivity : 0 ≤ p.m^2/r^2)]
  exact (add_le_add (add_le_add (add_le_add h₁ h₄) h₃) le_rfl).trans_eq
    (by unfold coefCap; ring)

def TailBound (M L D : ℝ) :=
  ∀ (T r A : ℝ) (p : Tone) (x : Cyl), 1 ≤ T → L ≤ r → |A| ≤ T^2 →
    Controlled p (M*T) → 0 ≤ x.1 →
    |op r (edge (cutoff L) p) x - A * edge (cutoff L) p x| ≤ D*T^2

theorem tail_bound (hL : 0 < L₀) (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 < D ∧ TailBound M L₀ D := by
  obtain ⟨B,hB,h⟩ := cutoff_cap L₀
  refine ⟨cost M L₀ B,cost_pos hM hB _,fun T r A p x hT hr ha hp hx ↦ ?_⟩
  have ht : 0 < T := by linarith
  have hb : 0 < B := by linarith
  by_cases h' : L₀ < x.1
  · have he : edge (cutoff L₀) p =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h')] with y hy
      simp [edge,cutoff_zero hL (le_of_lt hy)]
    rw [op_congr he,he.eq_of_nhds]
    have e (v : Cyl) : δ v (0 : Cyl → ℝ) = 0 := δ_const _ _
    simp [op,δ₂,e]
    exact mul_nonneg (cost_pos hM hB _).le (sq_nonneg _)
  have he : |Real.exp (-p.k*x.1)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.nonneg) hx
  have h₀ : |cutoff L₀ x.1| ≤ 1 := by
    have hy := ramp_mem (x.1/L₀)
    rw [cutoff,abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact sub_le_self _ hy.1
  obtain ⟨h₁,h₂⟩ := h _ ⟨hx,le_of_not_gt h'⟩
  have h₃ := hp.coeff hL hr ha
  have h₄ : |p.k| ≤ M*T := by rw [abs_of_nonneg hp.nonneg]; exact hp.rate
  rw [edge_error (cutoff_reg L₀),abs_mul,abs_mul]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  apply (mul_le_of_le_one_right (by positivity) he).trans
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc := coef_pos M L₀
  apply (add_le_add (add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_left h₄
    (by norm_num : (0:ℝ) ≤ 2)) h₁ (abs_nonneg _) (by positivity)))
    (mul_le_mul h₃ h₀ (abs_nonneg _) (by positivity))).trans
  unfold cost
  have hs : T ≤ T^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ M*B),
    mul_le_mul_of_nonneg_right (hT.trans hs) hb.le]

end Layers

end RobustWave
