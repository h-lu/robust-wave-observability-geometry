module

public import Solution.BasisWaves

/-! Assembling the axis patterns into the two families of motions used on a coefficient cube. -/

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
variable {A : (I → ℝ) →ₗ[ℝ] Jet d} {j k : Jet d} {M : ℝ}

theorem sum_mix (u : Vec d) (z : Flat d) :
    (∑ i, u i • mix (axis i)) z = (⟪u,z.2⟫,z.1 • u) := by
  simp only [sum_apply,smul_apply,mix,add_apply,tensor_eval,pairing,
    zero_mul,add_zero,zero_add,one_mul,inner_zero_left]
  apply Prod.ext
  · simp [Prod.fst_sum,axis,EuclideanSpace.inner_single_left,PiLp.inner_apply,mul_comm]
  · simp only [Prod.snd_sum,Prod.smul_snd,Prod.snd_add,smul_zero,add_zero]
    conv_rhs => rw [← sum_axis u]
    simp [Finset.smul_sum,smul_comm z.1]

theorem sum_diagonal (z : Flat d) :
    (∑ i : Fin d, diagonal (axis i)) z = ((d:ℝ)*z.1,z.2) := by
  simp only [sum_apply,diagonal,add_apply,tensor_eval,pairing,zero_mul,add_zero,zero_add,one_mul,
    inner_zero_left]
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_sum,Prod.snd_add,Prod.smul_snd,smul_zero,zero_add]
    simpa [axis,EuclideanSpace.inner_single_left] using sum_axis z.2

def standard (M : ℝ) (w : Row d) (y : Flat d) : Jet d :=
  w.1 • valueJet M + w.2.1 • firstJet (1,0) +
    (∑ i, w.2.2 i • firstJet (0,axis i)) +
    (∑ i, y.2 i • secondJet (mix (axis i))) +
    y.1 • ∑ i : Fin d, secondJet (diagonal (axis i))

theorem standard_first (M : ℝ) (w : Row d) (y : Flat d) :
    (standard M w y).1 = w := by
  simp only [standard,valueJet,firstJet,secondJet,Prod.fst_add,Prod.smul_fst,Prod.fst_sum]
  apply Prod.ext
  · simp [Prod.fst_sum]
  apply Prod.ext
  · simp [Prod.snd_sum,Prod.fst_sum]
  · simp [Prod.snd_sum,sum_axis]

theorem standard_motion (M : ℝ) (w : Row d) (y : Flat d) :
    Motion M w y (standard M w y) := by
  refine ⟨standard_first ..,fun z ↦ ?_⟩
  simp only [standard,valueJet,firstJet,secondJet,Prod.snd_add,Prod.smul_snd,Prod.snd_sum,
    smul_zero_bend,Finset.sum_const_zero,add_zero,add_apply,sum_mix]
  simp only [smul_apply,sum_diagonal,tensor_eval,pairing,one_mul,inner_zero_left,add_zero,
    turn,valueBend,Prod.smul_mk,Prod.mk_add_mk,smul_zero,smul_eq_mul]
  apply Prod.ext
  · simp; ring
  · simp

end Select

end RobustWave
