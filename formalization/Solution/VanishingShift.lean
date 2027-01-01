module

public import Solution.SpatialShift

/-! Cancellation of all lower order terms at vanishing first and second jets. -/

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


theorem corr_zero (h : Zero1 f x) (r : V → ℝ) : P.corr r f x = 0 := by
  simp [corr,h.val,h.first]

theorem op_zero (h : Zero2 f x) : P.op f x = 0 := by
  simp [op,high,low,h.val,h.first,h.second]

theorem d_op (hf : Sm f) (h : Zero2 f x) (v : V) :
    δ v (P.op f) x = - P.high (δ v f) x := by
  have he (i j : I) : δ v (δ (e i) (δ (e j) f)) = δ (e i) (δ (e j) (δ v f)) := by
    rw [δ_swap (δ_reg hf _),δ_swap hf v]
  rw [op,δ_sub hf (plus (P.high_reg hf) (P.low_reg hf)),
    δ_add (P.high_reg hf) (P.low_reg hf)]
  unfold high low
  rw [δ_sum (fun i ↦ total fun j ↦ times (P.reg i j) (δ_reg (δ_reg hf (e j)) (e i))),
    δ_sum (fun i ↦ times (P.smooth i) (δ_reg hf (e i)))]
  have hh (i : I) := δ_sum (s:=Finset.univ) (fun j ↦
    times (P.reg i j) (δ_reg (δ_reg hf (e j)) (e i))) v
  simp only [hh,δ_mul (P.reg _ _) (δ_reg (δ_reg hf _) _),δ_mul (P.smooth _) (δ_reg hf _),
    Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Finset.sum_apply,he,h.first,h.second,zero_mul,mul_zero,
    add_zero,zero_sub,Finset.sum_const_zero]

theorem d_corr (hr : Sm r) (hf : Sm f) (h : Zero2 f x) : Zero1 (P.corr r f) x := by
  refine ⟨P.corr_zero h.toZero1 r,fun v ↦ ?_⟩
  rw [corr,δ_sub (times (less (P.op_reg hr) hr) hf)
    (total fun i ↦ total fun j ↦ times (P.corr_coef hr i j) (δ_reg hf (e j))),
    δ_mul (less (P.op_reg hr) hr) hf,
    δ_sum (fun i ↦ total fun j ↦ times (P.corr_coef hr i j) (δ_reg hf (e j)))]
  have hh (i : I) := δ_sum (s:=Finset.univ)
    (fun j ↦ times (P.corr_coef hr i j) (δ_reg hf (e j))) v
  simp only [hh,δ_mul (P.corr_coef hr _ _) (δ_reg hf _),Pi.sub_apply,Pi.add_apply,Pi.mul_apply,
    Finset.sum_apply,h.val,h.first,h.second,zero_mul,mul_zero,add_zero,sub_zero,
    Finset.sum_const_zero]

end Recovery.Model

end RobustWave
