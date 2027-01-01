module

public import Solution.VanishingShift

/-! The third derivatives cancel in the commutator of the shifted operator and its first-order product correction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Model

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
variable (P : Model d)


theorem op_sum {α : Type*} {s : Finset α} {F : α → V → ℝ} (hf : ∀ i, Sm (F i)) :
    P.op (∑ i ∈ s, F i) = ∑ i ∈ s, P.op (F i) := by
  simp only [op,high,low,δ_sum hf,δ_sum (fun i ↦ δ_reg (hf i) _),Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  congr 2
  · rw [Finset.sum_comm (s:=s)]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

theorem derivative_commutes (hf : Sm f) (h : Zero2 f x) (v : V) :
    P.op (δ v f) x = δ v (P.op f) x := by
  rw [P.d_op hf h,op,Pi.sub_apply,Pi.add_apply,h.first]
  simp [low,h.second]

theorem commutes (hr : Sm r) (hf : Sm f) (h : Zero2 f x) :
    P.op (P.corr r f) x = P.corr r (P.op f) x := by
  have hh := less (P.op_reg hr) hr
  have hc (i j : I) := times (P.corr_coef hr i j) (δ_reg hf (e j))
  rw [corr,P.op_sub (times hh hf) (total fun i ↦ total fun j ↦ hc i j),P.product hh hf,
    P.op_sum (fun i ↦ total fun j ↦ hc i j)]
  conv_rhs => rw [corr]
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,P.corr_zero h.toZero1 _,add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [P.op_sum (hc i),Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [P.product (P.corr_coef hr i j) (δ_reg hf _),Pi.add_apply,
    P.corr_zero (h.down _) _,add_zero,Pi.mul_apply,P.derivative_commutes hf h]
  rfl

theorem op_germ (he : f =ᶠ[𝓝 x] g) : P.op f =ᶠ[𝓝 x] P.op g := by
  filter_upwards [he.eventually_nhds] with y hy
  change f =ᶠ[𝓝 y] g at hy
  have h₁ (u) := (δ_germ hy u).eq_of_nhds
  have h₂ (u v) := (δ_germ (δ_germ hy v) u).eq_of_nhds
  simp only [op,high,low,Finset.sum_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hy.eq_of_nhds,h₁,h₂]

end Recovery.Model

end RobustWave
