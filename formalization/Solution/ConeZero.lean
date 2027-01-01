module

public import Solution.ConePair

/-! The vertex argument in the frozen weak state space. The pairing on a shrinking section vanishes to first order because the limiting displacement is strongly continuous and vanishes at zero. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Endpoint
open Lorentz Metric
variable {d n : ℕ} {Ω K : Set (Vec d)} {b M t r : ℝ} {p : Vec d} {z : ℝ × Vec d}
    {hΩ : SmoothDomain Ω}

open Core
namespace Limit
variable (E₀ : Limit hΩ.admissible b M ((flat Ω).D \ K) n)

include E₀ in
theorem small_times : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ b ∧ 2*r ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (E₀.seq 0).hb),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r hr hr' hr''
  exact ⟨hr,hr'.le,by linarith⟩

theorem vertex_pos (hK : IsCompact K) (hk : K ⊆ Ω) (hp : K ⊆ closedBall p b) :
    E₀.pos 0 = 0 := by
  apply Core.value_ext (hB := hΩ.admissible)
  intro g
  obtain ⟨D,_,h⟩ := E₀.cone_test (hΩ := hΩ) hK hk hp g
  have hl : Tendsto (fun r : ℝ ↦ ‖E₀.pos 0‖ * (D*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun r : ℝ ↦ ‖E₀.pos 0‖ * (D*r)) (𝓝 0) (𝓝 (‖E₀.pos 0‖ * (D*0))) from
        (by fun_prop : Continuous (fun r : ℝ ↦ ‖E₀.pos 0‖ * (D*r))).tendsto 0)
      (s := Ioi 0))
  rw [inner_zero_right,real_inner_comm]
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hl
  filter_upwards [E₀.small_times (hΩ := hΩ)] with r hr
  exact h r hr.1 hr.2.1 hr.2.2 _ (left_mem_Icc.mpr hr.1.le)

theorem vertex_vel (hK : IsCompact K) (hk : K ⊆ Ω) (hp : K ⊆ closedBall p b) :
    E₀.vel = 0 := by
  have hz := E₀.vertex_pos (hΩ := hΩ) hK hk hp
  apply DualData.riesz_ext
  intro g
  rw [inner_zero_left]
  apply abs_nonpos_iff.mp
  obtain ⟨D,_,h⟩ := E₀.cone_test (hΩ := hΩ) hK hk hp g
  let L := Run.speedCost b M g
  have hl : Tendsto (fun r : ℝ ↦ ‖E₀.pos r‖ * D + r * L) (𝓝[>] 0) (𝓝 0) := by
    have hU : Tendsto E₀.pos (𝓝[>] 0) (𝓝 (E₀.pos 0)) := by
      refine (E₀.cont 0 E₀.time_zero).tendsto.mono_left ?_
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
      filter_upwards [E₀.small_times (hΩ := hΩ)] with r hr
      exact ⟨E₀.time_zero.1.trans hr.1.le,hr.2.1⟩
    have hi : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [hz] using! (hU.norm.mul_const D).add (hi.mul_const L)
  apply ge_of_tendsto hl
  filter_upwards [E₀.small_times (hΩ := hΩ)] with r hr
  have he := E₀.taylor g hr.1.le hr.2.1
  rw [hz,inner_zero_left,sub_zero,abs_sub_comm] at he
  have h₁ := h r hr.1 hr.2.1 hr.2.2 _ (right_mem_Icc.mpr hr.1.le)
  apply le_of_mul_le_mul_left _ hr.1
  rw [← abs_of_pos hr.1,← abs_mul]
  rw [abs_of_pos hr.1]
  have h₂ := (abs_sub_abs_le_abs_sub (r * ⟪E₀.vel,embed hΩ.admissible n g⟫)
    ⟪E₀.pos r,valL hΩ.admissible n g⟫).trans he
  unfold L
  linarith

theorem vertex_impossible (hK : IsCompact K) (hk : K ⊆ Ω) (hp : K ⊆ closedBall p b)
    (E₀ : Limit hΩ.admissible b M ((flat Ω).D \ K) n) : False := by
  have h := E₀.nontrivial
  rw [E₀.vertex_pos (hΩ := hΩ) hK hk hp,E₀.vertex_vel (hΩ := hΩ) hK hk hp] at h
  norm_num [stateSize] at h

end Limit

end Endpoint

end RobustWave
