module

public import Solution.RaySupport

/-! Real test columns and a compact comparison weight. The wave columns and the weight have separate cutoffs. -/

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

def part (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.imCLM else Complex.reCLM

variable (S Q)
def clock (z : Flat d) : ℝ := S.span⁻¹ • S.dt z
def cut : Flat d → ℝ := Packet.clip ∘ S.clock
def offset (z : Flat d) := S.K Q • (z-S.c)
def cover : Flat d → ℝ := Q.side S.c • (Packet.clip ∘ S.offset Q)
def raw (i : ColumnIndex d) := part i.2 ∘ physical (S.K Q) (S.wave Q i.1) S.c
def column (i : ColumnIndex d) : Flat d → ℝ := Q.side S.c • (S.cut * S.raw Q i)

theorem clock_reg : Sm S.clock := (contDiff_const (c := S.span⁻¹)).smul (contDiff_fst.sub contDiff_const)
theorem cut_reg : Sm S.cut := clip_reg.comp S.clock_reg
theorem offset_reg : Sm (S.offset Q) := (contDiff_const (c := S.K Q)).smul (contDiff_id.sub contDiff_const)
theorem cover_reg : Sm (S.cover Q) := contDiff_const.smul (clip_reg.comp (S.offset_reg Q))
theorem raw_reg (i : ColumnIndex d) : Sm (S.raw Q i) :=
  (part i.2).contDiff.comp (packet_reg ..)
theorem column_reg (i : ColumnIndex d) : Sm (S.column Q i) :=
  contDiff_const.smul (S.cut_reg.mul (S.raw_reg Q i))
theorem cover_nonneg (z : Flat d) : 0 ≤ S.cover Q z :=
  mul_nonneg (Q.side_pos _).le bump.nonneg
theorem cover_le (z : Flat d) : S.cover Q z ≤ Q.side S.c :=
  mul_le_of_le_one_right (Q.side_pos _).le bump.le_one

theorem clock_abs (z : Flat d) : ‖S.clock z‖ = |S.dt z| / S.span := by
  simp [clock,abs_of_pos S.span_pos,div_eq_inv_mul]

theorem offset_norm (z : Flat d) : ‖S.offset Q z‖ = S.K Q * dist z S.c := by
  rw [offset,norm_smul,Real.norm_eq_abs,abs_of_pos (S.Kpos Q),dist_eq_norm]

theorem profile_reg (i : ToneIndex d) : Sm (S.profileAt Q i) := place_reg ..

variable {S Q}

theorem time_in (h : |S.dt z| < S.span/2) : S.cut =ᶠ[𝓝 z] (1 : Flat d → ℝ) := by
  have h' : ‖S.clock z‖ < 1/2 := by
    rw [clock_abs,div_lt_iff₀ S.span_pos]; linarith only [h]
  filter_upwards [S.clock_reg.continuous.norm.continuousAt.eventually_lt continuousAt_const h']
    with y hy using bump_in hy.le

theorem time_out (h : S.span < |S.dt z|) : S.cut =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  have h' : 1 < ‖S.clock z‖ := by rw [clock_abs,one_lt_div S.span_pos]; exact h
  filter_upwards [continuousAt_const.eventually_lt S.clock_reg.continuous.norm.continuousAt h']
    with y hy using bump_out hy.le

theorem near.cover (hn : S.near Q z) : S.cover Q z = Q.side S.c := by
  have he : ‖S.offset Q z‖ ≤ 1/2 := by
    rw [S.offset_norm]
    apply (mul_le_mul_of_nonneg_left (show dist z S.c ≤ S.meshStep Q from hn) (S.Kpos Q).le).trans
    have := S.Kpos Q
    unfold meshStep; field_simp; norm_num
  simp [Station.cover,bump_in he]

theorem cover_out (h : 1 < ‖S.offset Q z‖) : S.cover Q =ᶠ[𝓝 z] (0 : Flat d → ℝ) := by
  filter_upwards [continuousAt_const.eventually_lt (S.offset_reg Q).continuous.norm.continuousAt h] with y hy
  simp [cover,bump_out hy.le]

theorem cover_tube (h : ‖S.offset Q z‖ ≤ 1) : S.tube Q z := by
  rw [S.offset_norm] at h
  have h' : dist z S.c ≤ 1 / S.K Q := by rw [le_div_iff₀ (S.Kpos Q),mul_comm]; exact h
  have hk := S.Kpos Q
  have ht := (S.dt_le z).trans h'
  refine ⟨ht.trans ((by gcongr; norm_num : 1/S.K Q ≤ 50/S.K Q).trans (S.narrow Q)),?_⟩
  apply (dist_triangle z S.c _).trans
  rw [dist_comm S.c,S.dist_line]
  apply (add_le_add h' ht).trans
  field_simp; norm_num

end Station

end Packet

end RobustWave
