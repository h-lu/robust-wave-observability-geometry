module

public import Solution.Batch

/-! Massive group velocity, phase size and angular error. The two lengths use the same transverse scale. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

variable {C : Pencil d} {K : ℝ}

theorem long_bounds (C : Pencil d) (b : Bool) : C.l ≤ C.length b ∧ C.length b ≤ 2*C.l := by
  unfold Pencil.length
  split <;> constructor <;> linarith [C.high]

theorem phase_norm (C : Pencil d) (i : ToneIndex d) : ‖C.tone i‖ = C.freq i.2 := by
  simp [Pencil.tone,phase,Prod.norm_def,norm_smul,C.ray_unit,
    abs_of_pos (lt_of_lt_of_le zero_lt_one (C.freq_high i.2)),
    abs_of_pos (lt_of_lt_of_le zero_lt_one (C.long i.2)),max_eq_left (C.le_freq i.2)]

theorem phase_mass (C : Pencil d) (i : ToneIndex d) :
    form (C.tone i) (C.tone i) = -(C.N^2) := by
  rw [Pencil.tone,phase_form _ (C.ray_unit _),C.dispersion]; ring

theorem phase_speed (C : Pencil d) (i : ToneIndex d) :
    speed (C.tone i) = (C.length i.2 / C.freq i.2) • C.ray i.1 := by
  simp [speed,Pencil.tone,phase,smul_smul,div_eq_inv_mul]

theorem speed_norm (C : Pencil d) (i : ToneIndex d) : ‖speed (C.tone i)‖ ≤ 1 := by
  have hh := zero_lt_one.trans_le (C.freq_high i.2)
  have hl := zero_lt_one.trans_le (C.long i.2)
  rw [phase_speed,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hl hh),C.ray_unit,mul_one]
  exact (div_le_one hh).mpr (C.le_freq _)

theorem lag (hK : 1 ≤ K) (he : C.l = K^4) (hN : |C.N| ≤ K) (b : Bool) :
    1-C.length b/C.freq b ≤ 1/K := by
  have hl : K^4 ≤ C.length b := he ▸ (long_bounds C b).1
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hp : 0 < C.freq b := zero_lt_one.trans_le (C.freq_high b)
  have hm : C.N^2 ≤ K^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hN 2
  have hw : C.freq b - C.length b ≤ 1 := by
    have hh : C.freq b ≤ C.length b + 1 := by
      apply le_of_sq_le_sq _ (by linarith [C.long b])
      rw [C.dispersion]
      linarith [sq_nonneg K,pow_le_pow_right₀ hK (show 2 ≤ 4 by omega)]
    linarith
  rw [show 1-C.length b/C.freq b = (C.freq b-C.length b)/C.freq b by field_simp,
    div_le_div_iff₀ hp hk,one_mul]
  exact (mul_le_of_le_one_left hk.le hw).trans
    ((le_self_pow₀ hK (by norm_num : 4 ≠ 0)).trans (hl.trans (C.le_freq b)))

theorem speed_dist (hK : 1 ≤ K) (he : C.l = K^4) (hN : |C.N| ≤ K) (hr : C.r = 1/(100*K))
    (i : ToneIndex d) : dist (speed (C.tone i)) C.v ≤ 2/K := by
  have hk := zero_lt_one.trans_le hK
  have hf := zero_lt_one.trans_le (C.freq_high i.2)
  apply (dist_triangle _ (C.ray i.1) _).trans
  have hh := C.ray_dist i.1
  rw [hr] at hh
  rw [phase_speed,dist_eq_norm _ (C.ray i.1),
    show (C.length i.2 / C.freq i.2) • C.ray i.1 - C.ray i.1 =
      (C.length i.2 / C.freq i.2 - 1) • C.ray i.1 by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,C.ray_unit,mul_one,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one hf).mpr (C.le_freq _)))]
  have hl := lag hK he hN i.2
  linarith [show 1/K+48*(1/(100*K)) ≤ 2/K by field_simp; norm_num]

end Packet

end RobustWave
