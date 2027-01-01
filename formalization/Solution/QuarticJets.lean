module

public import Solution.FiveNodes

/-! Vector-valued quadratic paths, interpolated after a bilinear operation. This separates the geometric parametrization from the choice of jet. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
open Layer Lorentz.Repair
local notation "Sm" => ContDiff ℝ ∞
variable {f g : Flat d → ℝ} {z x y p : Flat d} {u h : ℝ}

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

def quad (a : Fin 3 → E) (s : ℝ) := ∑ i, s^i.val • a i

theorem quad_eval (a : Fin 3 → E) (s : ℝ) :
    quad a s = a 0 + s • a 1 + s^2 • a 2 := by
  simp [quad,Fin.sum_univ_succ,add_assoc]

theorem bilinear_eval (a : Fin 3 → E) (B : E →ₗ[ℝ] E →ₗ[ℝ] V) (s : ℝ) :
    B (quad a s) (quad a s) = ∑ i, ∑ j, s^(i.val+j.val) • B (a i) (a j) := by
  simp [quad,map_sum,map_smul,Finset.smul_sum,pow_add,mul_smul]
  rw [Finset.sum_comm]; simp [smul_smul,mul_comm]

theorem quartic (hr : 0 < r) (a : Fin 3 → E) (B : E →ₗ[ℝ] E →ₗ[ℝ] V) :
    ∑ i : Fin 5, factor r i • B (quad a (r*grid i)) (quad a (r*grid i)) =
      B (quad a 1) (quad a 1) := by
  simp only [bilinear_eval,Finset.smul_sum,smul_smul,one_pow,one_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul,moment hr (show i.val+j.val ≤ 4 by omega),one_smul]

theorem tensor_add (x x' y : Flat d) : tensor (x+x') y = tensor x y + tensor x' y := by
  apply ContinuousLinearMap.ext; intro z
  simp [tensor_eval,pairing,inner_add_left,add_mul,add_smul,add_assoc,add_left_comm]

theorem tensor_smul (c : ℝ) (x y : Flat d) : tensor (c • x) y = c • tensor x y := by
  apply ContinuousLinearMap.ext; intro z
  simp [tensor_eval,pairing,real_inner_smul_left,← mul_smul]
  module

def waveCos (d : ℕ) : Row d →ₗ[ℝ] Row d →ₗ[ℝ] Jet d :=
  LinearMap.mk₂ ℝ (fun (x y : Row d) ↦ (((x.1*y.1,0),-tensor x.2 y.2) : Jet d))
    (by intro a b c; simp [tensor_add,add_mul,Prod.mk_add_mk]; exact add_comm ..)
    (by intro t a b; simp [tensor_smul,Prod.smul_mk,mul_assoc])
    (by
      intro a b c
      apply Prod.ext
      · simp [mul_add,Prod.mk_add_mk]
      apply ContinuousLinearMap.ext; intro z
      simp [tensor_eval,smul_add]; exact add_comm ..)
    (by
      intro t a b
      apply Prod.ext
      · simp [Prod.smul_mk]; ring
      apply ContinuousLinearMap.ext; intro z
      simp [tensor_eval,smul_comm t])

def waveSin (d : ℕ) : Row d →ₗ[ℝ] Row d →ₗ[ℝ] Jet d :=
  LinearMap.mk₂ ℝ (fun (x y : Row d) ↦ firstJet (x.1 • y.2))
    (by intro a b c; simp [firstJet,add_smul,Prod.mk_add_mk])
    (by intro t a b; simp [firstJet,mul_smul,Prod.smul_mk,smul_zero_bend])
    (by intro a b c; simp [firstJet,smul_add,Prod.mk_add_mk])
    (by intro t a b; simp [firstJet,smul_comm t,Prod.smul_mk,smul_zero_bend])

end Select

end RobustWave
