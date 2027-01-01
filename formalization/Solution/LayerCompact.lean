module

public import Solution.LayerTable

/-! Compact coefficient sets. The crossing row retains the two first-order diagonals and its stronger restriction on the relative change of radius. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layer.Table
local notation "Sm" => ContDiff ℝ ∞
variable {L : Symbol} {C s r M : ℝ} {a : Row}

def Rows (L : Symbol) (C : ℝ) : Set Row :=
  {a | ‖a‖ ≤ C ∧ a 3 * a 4 = 1 ∧
    (L.diag = 0 → |a 7 + 1| ≤ C*a 0 ∧ |a 9 - 1| ≤ C*a 0 ∧ |a 10| ≤ C*a 0)}

def Box (L : Symbol) (C : ℝ) := Rows L C ×ˢ Icc (0:ℝ) 1

theorem compact (L : Symbol) (C : ℝ) : IsCompact (Box L C) := by
  apply IsCompact.prod _ isCompact_Icc
  apply (isCompact_closedBall (0:Row) C).of_isClosed_subset
  · have hc : IsClosed {a : Row | L.diag = 0 →
        |a 7 + 1| ≤ C*a 0 ∧ |a 9 - 1| ≤ C*a 0 ∧ |a 10| ≤ C*a 0} := by
      by_cases h : L.diag = 0
      · simp only [h,true_implies]
        have u : Continuous (fun a : Row ↦ C*a 0) := by fun_prop
        exact (isClosed_le (show Continuous (fun a : Row ↦ |a 7 + 1|) by fun_prop) u).inter
          ((isClosed_le (show Continuous (fun a : Row ↦ |a 9 - 1|) by fun_prop) u).inter
            (isClosed_le (show Continuous (fun a : Row ↦ |a 10|) by fun_prop) u))
      · simp [h]
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (by fun_prop : Continuous (fun a : Row ↦ a 3 * a 4)) continuous_const).inter hc)
  · intro a ha
    simpa [Metric.mem_closedBall] using ha.1

theorem valid (L : Symbol) (C : ℝ) : (family L).Valid (Box L C) := by
  rintro ⟨a,t⟩ ⟨⟨_,hi,h⟩,_⟩ (he : a 0 = 0)
  refine ⟨left_ne_zero_of_mul (hi ▸ one_ne_zero),fun hd ↦ ?_⟩
  obtain ⟨hg,hl,hr⟩ := h hd
  simp only [he,mul_zero,abs_nonpos_iff] at hg hl hr
  have h1 : a 7 = -1 := eq_neg_of_add_eq_zero_left hg
  have h2 : a 9 = 1 := sub_eq_zero.mp hl
  simp [family,radial,travel,col,hr,h1,h2]

theorem component (ha : a ∈ Rows L C) (i : Fin 11) : |a i| ≤ C :=
  (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm a i).trans ha.1)

theorem b_change (ha : a ∈ Rows L C) (h0 : 0 < a 0) (h1 : a 0 ≤ 1) (t : ℝ) :
    |(family L).base (a,t) - ((a 1)^2 - a 3 * L.diag)| ≤ 3*C ^ 2 * a 0 := by
  have hC := le_trans (norm_nonneg _) ha.1
  have he : |a 0 * a 2 * ramp t| ≤ C * a 0 := by
    rw [abs_mul,abs_mul,abs_of_pos h0,abs_of_nonneg (ramp_mem t).1,mul_comm C]
    exact (mul_le_of_le_one_right (by positivity) (ramp_mem t).2).trans
      (mul_le_mul_of_nonneg_left (component ha _) h0.le)
  let u := a 0 * a 2 * ramp t
  have hf : |2*a 1 + u| ≤ 3*C := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hd : |u| ≤ C := he.trans (mul_le_of_le_one_right hC h1)
    linarith only [component ha 1,hd]
  change |(a 1 + u)^2 - a 3 * L.diag - (a 1^2 - a 3 * L.diag)| ≤ _
  rw [show (a 1 + u)^2 - a 3 * L.diag - (a 1^2 - a 3 * L.diag) = (2*a 1 + u)*u by ring,
    abs_mul]
  exact (mul_le_mul hf he (abs_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)

def Supplied (L : Symbol) (C r M : ℝ) :=
  ∀ a ∈ Rows L C, 0 < a 0 → a 0 ≤ r → ∀ s ∈ Icc (0:ℝ) 1, ∀ α β : ℝ,
    let P := family L
    let z : Point Base := ((a,s),α,β)
    ContDiffAt ℝ ∞ P.wave z ∧ P.J.op P.wave z = P.potential z * P.wave z ∧
      |P.potential z - ((a 1)^2 - a 3 * L.diag)| ≤ M * a 0

theorem supplies (L : Symbol) (C : ℝ) : ∃ r M, 0 < r ∧ 0 < M ∧ Supplied L C r M := by
  obtain ⟨r,M,hr,hM,h⟩ := (family L).uniform (compact L C) (valid L C) (cut L)
  refine ⟨min r 1,M+3*C ^ 2+1,lt_min hr one_pos,by positivity,?_⟩
  intro a ha h₀ h₁ t ht α β
  let z : Point Base := ((a,t),α,β)
  obtain ⟨hS,hE,hV⟩ := h z ⟨ha,ht⟩ h₀ (le_min_iff.mp h₁).1 ha.2.1
  refine ⟨hS,hE,?_⟩
  change |(family L).potential z - _| ≤ _
  apply (abs_sub_le _ ((family L).base (a,t)) _).trans
  apply (add_le_add hV (b_change ha h₀ (le_min_iff.mp h₁).2 t)).trans
  change M * a 0 + _ ≤ _
  linarith

end Layer.Table

end RobustWave
