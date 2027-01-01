module

public import Solution.FiniteCollection
public import Solution.OrderedMass

/-! Real-mass parameters with an exact finite range of good derivative orders. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Real Rays Select
variable {p : Fuel} {α β a c b N : ℝ} {j k : ℕ}


def resolution (j : ℕ) := ((j:ℝ)+1)⁻¹
theorem res_pos (j : ℕ) : 0 < resolution j := by unfold resolution; positivity

structure Rung (j : ℕ) (α N : ℝ) (p : Fuel) : Prop where
  mass : p.N = N
  level : p.l = α*N
  amp : p.μ = exp (resolution j * (α*N))
  good : p.Good j

theorem Rung.orders (h : Rung j α N p) (hg : p.Good k) : k ≤ j := by
  by_contra! hn
  have hh := (p.good_down hg (show j+1 ≤ k from hn)).2
  rw [Nat.cast_add,Nat.cast_one,h.amp,log_exp,←h.level,add_mul (j:ℝ)] at hh
  have he : ((j:ℝ)+1)*(resolution j*p.l) = p.l := by
    rw [←mul_assoc,resolution,mul_inv_cancel₀ (by positivity),one_mul]
  linarith only [he,hh,Nat.cast_nonneg (α:=ℝ) j]

theorem Rung.wall_price (h : Rung j α N p) (hj : 8 ≤ j) :
    p.μ^2 * (p.μ^2 * exp (-p.l/2)) ≤ 1 := by
  have hh := (p.good_down h.good hj).2
  norm_num at hh
  rw [←mul_assoc,←pow_add,←exp_log p.pos,←exp_nat_mul,←exp_add,exp_le_one_iff]
  norm_num
  linarith

theorem rungs (hα : 0 < α) (ha : α ≤ 1) (j : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∃ p, Rung j α N p := by
  have he := res_pos j
  have hu := (tendsto_id.atTop_mul_const hα : Tendsto (fun N : ℝ ↦ N*α) atTop atTop)
  have hm := (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (mul_pos he hα)))
  filter_upwards [eventually_ge_atTop (0:ℝ),hu.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop ((j:ℝ)*(j+1))),
    hm.eventually (eventually_ge_atTop (max (4:ℝ) j)),
    Packet.linear_exp (mul_pos he hα) 1] with N h₀ hn hk hm' hh
  simp only [Function.comp_apply,id_eq,mul_assoc (resolution j),one_mul] at hh hm'
  rw [mul_comm N] at hn hk
  have hb := mul_le_of_le_one_left h₀ ha
  refine ⟨⟨_,_,_,(le_max_left _ _).trans hm',hn,hb.trans hh,(abs_of_nonneg h₀).le.trans hh,hb⟩,
    rfl,rfl,rfl,(le_max_right _ _).trans hm',?_⟩
  change (j:ℝ)*(log (exp (resolution j*(α*N)))+1) ≤ α*N
  rw [log_exp]
  have eq : ((j:ℝ)+1)*(resolution j*(α*N)) = α*N := by
    rw [←mul_assoc,resolution,mul_inv_cancel₀ (by positivity),one_mul]
  have ht : (j:ℝ) ≤ resolution j*(α*N) := by
    rw [resolution,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
    exact hk
  linarith only [eq,ht]

end Recovery.Compass.Plan

end RobustWave
