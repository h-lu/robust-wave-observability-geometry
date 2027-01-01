module

public import Solution.HalfForm
public import TauCeti.Analysis.Sobolev.Trace.OddReflection
public import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry

/-! An isometric change of variables keeping the distinguished inward coordinate first. In particular it works in dimension one. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "N" => WithLp 2 (ℝ × Vec m)
local notation "H" => normalHalfSpace (E := Vec m) 0


variable (m) in
def normalJoin : N ≃ₗᵢ[ℝ] V where
  toFun z := WithLp.toLp 2 (Fin.cons z.fst z.snd.ofLp)
  invFun z := WithLp.toLp 2 (z 0, WithLp.toLp 2 (fun i : Fin m ↦ z i.succ))
  map_add' := by
    intro x y
    ext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro r x
    ext i
    cases i using Fin.cases <;> simp
  left_inv := by
    intro x
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · ext i
      simp
  right_inv := by
    intro x
    ext i
    cases i using Fin.cases <;> simp
  norm_map' := by
    intro x
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

@[simp] theorem normalJoin_zero (z : N) : normalJoin m z 0 = z.fst := by simp [normalJoin]

@[simp] theorem normalJoin_fst (z : V) : ((normalJoin m).symm z).fst = z 0 := rfl

variable (m) in
theorem normalJoin_pre : (H : Set N) = normalJoin m ⁻¹' (upper m : Set V) := by
  rw [coe_normalHalfSpace]
  ext x
  change 0 < x.fst ↔ 0 < normalJoin m x 0
  rw [normalJoin_zero]

theorem normalLinear_zero (x : N) :
    normalReflection (Vec m) 0 x = normalLinearReflection (Vec m) x := by
  simp [normalReflection_apply,normalLinearReflection_apply]

theorem normalLinear_fixed {x : N} (h : x.fst = 0) :
    normalLinearReflection (Vec m) x = x := by
  rw [normalLinearReflection_apply,h,neg_zero,← h]
  rfl

end RobustWave
