module

public import Solution.InnerRegion

/-! Unit intervals in the reciprocal height. On the tube scale the reciprocal heights stay comparable, including across ties of the active branches. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace StarFront
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

namespace Region
variable (P : Region d) {x y z : Flat d} {J : ℝ}

def m (x : Flat d) := 1 + P.a / P.h x

def Active (x : Flat d) := |x.1| ≤ P.b + P.a ∧ 0 < P.h x
def band (J : ℝ) (x : Flat d) :=
  P.Active x ∧ 1 ≤ J ∧ J ≤ P.m x ∧ P.m x ≤ J+1

def coreSet (z : Flat d) := ‖z.2-P.p‖ ≤ P.r
def bulk (P : Region d) := P.M + P.a

theorem bulk_pos : 0 < P.bulk := by unfold bulk; linarith [P.large,P.margin]
theorem lip_nonneg : 0 ≤ P.L := zero_le_one.trans P.lipPos
theorem short_pos : 0 < P.τ := P.short.1

variable {P}

theorem m_gt (hz : 0 < P.h z) : 1 < P.m z := lt_add_of_pos_right _ (div_pos P.margin hz)
theorem m_mul (hz : 0 < P.h z) : P.m z * P.h z = P.h z + P.a := by
  rw [m,add_mul,one_mul,div_mul_cancel₀ _ hz.ne']

theorem core_m (hz : P.coreSet z) : P.m z ≤ 2 := by
  have hu := P.core z hz
  unfold m; linarith [(div_le_one (P.margin.trans hu)).mpr hu.le]

namespace Active
theorem loc (hz : P.Active z) : z.2 ∈ P.D := P.loc _ hz.1 hz.2.le
theorem norm (hz : P.Active z) : ‖z‖ ≤ P.M := (P.bound z hz.1 hz.loc).1
theorem time (hz : P.Active z) : |z.1| ≤ P.M := (P.bound z hz.1 hz.loc).2.1
theorem space (hz : P.Active z) : ‖z.2-P.p‖ ≤ P.M := (P.bound z hz.1 hz.loc).2.2.1
theorem height (hz : P.Active z) : P.h z ≤ P.M := (P.bound z hz.1 hz.loc).2.2.2
end Active

namespace band
variable (hz : P.band J z)
include hz

theorem pos : 0 < J := zero_lt_one.trans_le hz.2.1
theorem low : P.a ≤ J*P.h z := by
  have hh := mul_le_mul_of_nonneg_right hz.2.2.2 hz.1.2.le
  rw [m_mul hz.1.2] at hh
  linarith

theorem high : J * P.h z ≤ P.bulk := by
  have hh := mul_le_mul_of_nonneg_right hz.2.2.1 hz.1.2.le
  rw [m_mul hz.1.2] at hh
  exact hh.trans (add_le_add hz.1.height le_rfl)

theorem dur : P.τ/J ≤ 1 :=
  (div_le_self P.short_pos.le hz.2.1).trans P.short.2

theorem close (he : dist y z ≤ 2*(P.τ/J)) :
    P.h z / 2 ≤ P.h y ∧ P.h y ≤ 2*P.h z := by
  have hy : ‖y‖ ≤ P.M+2 := by
    have hh := dist_triangle y z 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith [hz.dur,hz.1.norm]
  have hl := (P.lip _ hy z (by linarith [hz.1.norm])).trans
    (mul_le_mul_of_nonneg_left he P.lip_nonneg)
  have hp := mul_le_mul_of_nonneg_left hl hz.pos.le
  rw [show J*(P.L*(2*(P.τ/J))) = 2*P.L*P.τ by have := hz.pos; field_simp] at hp
  have hu : |P.h y - P.h z| ≤ P.h z/4 := by
    apply le_of_mul_le_mul_left _ hz.pos
    linarith [hz.low,P.narrow]
  constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,hz.1.2]

theorem comparable (he : dist y z ≤ 2*(P.τ/J)) :
    0 < P.h y ∧ J ≤ 2*P.m y ∧ P.m y ≤ 4*J := by
  obtain ⟨hl,hu⟩ := hz.close he
  have hy : 0 < P.h y := by linarith [hz.1.2]
  have h₁ := div_le_div_of_nonneg_left P.margin.le hy hu
  have h₂ := div_le_div_of_nonneg_left P.margin.le (half_pos hz.1.2) hl
  rw [show P.a / (2*P.h z) = P.a/P.h z/2 by ring] at h₁
  rw [show P.a / (P.h z/2) = 2*(P.a/P.h z) by ring] at h₂
  have ⟨h₃,h₄⟩ := hz.2.2
  unfold m at h₃ h₄ ⊢
  exact ⟨hy,by linarith,by linarith [hz.2.1]⟩

end band

end Region

end StarFront

end RobustWave
