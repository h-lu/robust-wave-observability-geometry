module

public import Solution.WallStraightening

/-! Smooth coordinates for the hyperplane of a division fiber, in exactly one dimension less. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

namespace Divide.Fiber
variable {d : ℕ}

theorem parameters (J : Fiber (Vec d)) :
    ∃ (u : Vec d → Vec (d-1)) (v : Vec (d-1) → Vec d), Sm u ∧ Sm v ∧
      ∀ x, v (u x) = J.point (x,0) := by
  let l := J.linear
  have hn : l.toLinearMap ≠ 0 := fun h ↦ one_ne_zero <| J.dual.symm.trans
    (DFunLike.congr_fun h J.vec)
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [finrank_euclideanSpace_fin] at hd
  have hm : Module.finrank ℝ l.ker = Module.finrank ℝ (Vec (d-1)) := by
    rw [finrank_euclideanSpace_fin]; omega
  let e := (LinearEquiv.ofFinrankEq _ _ hm).toContinuousLinearEquiv
  let p := ContinuousLinearMap.id ℝ (Vec d) - l.smulRight J.vec
  have hp (x) : p x ∈ l.ker := by
    change J.linear (x-J.linear x • J.vec) = 0
    rw [map_sub,map_smul,J.dual,smul_eq_mul,mul_one,sub_self]
  let q := p.codRestrict l.ker hp
  refine ⟨fun x ↦ e (q (x-J.origin)),fun v ↦ J.origin + l.ker.subtypeL (e.symm v),
    e.contDiff.comp (q.contDiff.comp (contDiff_id.sub contDiff_const)),
    contDiff_const.add (l.ker.subtypeL.contDiff.comp e.symm.contDiff),fun x ↦ ?_⟩
  dsimp only
  rw [e.symm_apply_apply]
  change J.origin + (x-J.origin-J.height x • J.vec) = J.point (x,0)
  simp only [point,zero_sub,neg_mul,one_mul,neg_smul]
  abel

theorem distance (J : Fiber (Vec d)) (x : Vec d) :
    dist (J.point (x,0)) x = |J.height x| * ‖J.vec‖ := by
  simp [point,dist_eq_norm,norm_smul]

end Divide.Fiber

end Rays

end RobustWave
