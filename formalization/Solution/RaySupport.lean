module

public import Solution.TubeRise

/-! The exact moving supports fit inside the common tube. On a mesh ball the traveling and temporal cutoffs are both constant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront
namespace Station
variable {S : Station P} {Q : Batch P}

theorem profile_norm (S : Station P) (Q : Batch P) (i : ToneIndex d) (z : Flat d) :
    ‖(S.profileAt Q i z).2.2‖ = S.K Q * ‖z.2-S.c.2-S.dt z • S.driftV Q i‖ := by
  simp [profileAt,place_apply,norm_smul,abs_of_pos (S.Kpos Q),dt]

theorem line_dist (S : Station P) (z : Flat d) :
    dist z (S.line z) = ‖z.2-S.c.2-S.dt z • S.dir‖ := by
  simp [line,dt,dist_eq_norm,Prod.norm_def,sub_add_eq_sub_sub]

namespace onRay
variable {i : ToneIndex d} (ha : S.onRay Q i z)
include ha
theorem tube : S.tube Q z := by
  refine ⟨ha.1,?_⟩
  rw [S.line_dist]
  have h₁ : ‖z.2-S.c.2-S.dt z • S.driftV Q i‖ ≤ 1/S.K Q := by
    rw [le_div_iff₀ (S.Kpos Q),mul_comm,←S.profile_norm]
    exact ha.2
  have h₂ : ‖S.dt z • S.driftV Q i - S.dt z • S.dir‖ ≤ 2/S.K Q := by
    rw [← smul_sub,norm_smul,norm_eq_abs,←dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (ha.1.trans S.span_le)).trans (S.follows Q i)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (S.dt z • S.driftV Q i) _).trans
  apply (add_le_add h₁ h₂).trans
  have := S.Kpos Q
  field_simp; norm_num

theorem place_bound : S.profileAt Q i z ∈ closedBall (0 : Domain d) 2 := by
  rw [mem_closedBall,dist_zero_right]
  simp only [Prod.norm_def,max_le_iff]
  have hi : (S.K Q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (S.K1 Q)
  rw [profileAt,place_apply]
  have ha' := ha.2
  rw [profileAt,place_apply] at ha'
  simp only [Real.norm_eq_abs,abs_inv,abs_of_pos (S.Kpos Q)]
  exact ⟨(ha.1.trans S.span_le).trans (by norm_num),
    ⟨hi.trans (by norm_num),(S.bound Q i).trans (by norm_num)⟩,ha'.trans (by norm_num)⟩
end onRay

def near (S : Station P) (Q : Batch P) (z : Flat d) := dist z S.c ≤ S.meshStep Q

namespace near
variable (hn : S.near Q z)
include hn
theorem inner : |S.dt z| < S.span/2 := by
  apply (S.dt_le z).trans_lt
  apply (show dist z S.c ≤ S.meshStep Q from hn).trans_lt
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (S.narrow Q) (by norm_num : (0:ℝ) ≤ 2))
  have := S.Kpos Q
  unfold meshStep; field_simp; norm_num

theorem flat (i : ToneIndex d) : ‖(S.profileAt Q i z).2.2‖ < 1/2 := by
  rw [S.profile_norm]
  have h₁ : ‖z.2-S.c.2‖ ≤ S.meshStep Q := by
    rw [←dist_eq_norm]; exact (le_max_right ..).trans hn
  have h₂ : ‖S.dt z • S.driftV Q i‖ ≤ S.meshStep Q := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (S.bound Q i)).trans ((S.dt_le z).trans hn)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add h₁ h₂)) (S.Kpos Q).le)
  have := S.Kpos Q
  unfold meshStep; field_simp; norm_num

theorem on (i : ToneIndex d) : S.onRay Q i z :=
  ⟨by linarith only [hn.inner,S.span_pos],by linarith only [hn.flat i]⟩

theorem tube : S.tube Q z := by
  refine ⟨by linarith only [hn.inner,S.span_pos],?_⟩
  have h₁ := dist_triangle z S.c (S.line z)
  rw [dist_comm S.c,S.dist_line] at h₁
  apply h₁.trans
  apply (add_le_add (show dist z S.c ≤ S.meshStep Q from hn) ((S.dt_le z).trans hn)).trans
  have := S.Kpos Q
  unfold meshStep; field_simp; norm_num

theorem reverse : Q.side z ≤ exp 1 * Q.side S.c := by
  have h := P.lip _ hn.tube.norm S.c (by linarith [S.band.1.norm])
  have hl : dist z S.c ≤ 50/S.K Q := by
    apply (show dist z S.c ≤ S.meshStep Q from hn).trans
    have := S.Kpos Q
    unfold meshStep; field_simp; norm_num
  have hp := S.band.score_pair (y:=z) (Or.inr ⟨rfl,rfl⟩) hn.tube.close (S.Kpos Q) Q.lpos
    (Q.width_score S.one) (((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left hl P.lip_nonneg))
  rw [Batch.side,Batch.side,←exp_add,exp_le_exp]
  linarith only [hp]

end near

end Station

end Packet

end RobustWave
