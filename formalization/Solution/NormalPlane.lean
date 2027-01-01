module

public import Solution.OrthogonalChart

/-! The Euclidean tangent embedding, including its orthogonal decomposition identity. -/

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

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p : X} {x y u v w : Vec d} {s t : ℝ}

namespace Ortho
variable {n : ℕ} {ρ : Vec d → ℝ} {G : Vec d →L[ℝ] Vec d →L[ℝ] ℝ}
  {U : Fin n → Vec d} {V : Fin n → Vec d → Vec d}


structure Plane (n d : ℕ) where
  axes : Vec n →ₗᵢ[ℝ] Vec d
  normal : Vec d
  unit : ‖normal‖ = 1
  orthogonal : ∀ y, ⟪normal,axes y⟫ = 0
  spans : ∀ x : Vec d, ∃ y, x = ⟪normal,x⟫ • normal + axes y

def tangents (n : ℕ) : Vec n →ₗᵢ[ℝ] Vec (n+1) where
  toFun x := normalJoin n (WithLp.toLp 2 (0,x))
  map_add' a b := by
    rw [←map_add]; congr 1
    exact WithLp.ofLp_injective 2 (by simp)
  map_smul' r a := by
    simp only [RingHom.id_apply,←map_smul]
    congr 1
    exact WithLp.ofLp_injective 2 (by simp)
  norm_map' a := by
    change ‖normalJoin n (WithLp.toLp 2 (0,a))‖ = ‖a‖
    rw [(normalJoin n).norm_map,← sq_eq_sq₀ (by positivity) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2]; simp

theorem tangents_zero (a : Vec n) : tangents n a 0 = 0 := normalJoin_zero _
theorem tangents_succ (a : Vec n) (i : Fin n) : tangents n a i.succ = a i := by
  change normalJoin n (WithLp.toLp 2 (0,a)) i.succ = _
  simp [normalJoin]

def plane (n : ℕ) : Plane n (n+1) where
  axes := tangents n
  normal := axis 0
  unit := by simp [axis]
  orthogonal y := by simp [axis,EuclideanSpace.inner_single_left,tangents_zero]
  spans x := by
    refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ x i.succ),?_⟩
    ext i
    cases i using Fin.cases <;> simp [axis,EuclideanSpace.inner_single_left,tangents_zero,
      tangents_succ]

theorem Plane.decomp (E : Plane n d) (a : Vec d) :
    a = ⟪E.normal,a⟫ • E.normal + E.axes (ContinuousLinearMap.adjoint
      E.axes.toContinuousLinearMap a) := by
  obtain ⟨y,hy⟩ := E.spans a
  have hk := congr_arg (ContinuousLinearMap.adjoint E.axes.toContinuousLinearMap) hy
  have hh : ContinuousLinearMap.adjoint E.axes.toContinuousLinearMap E.normal = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
    exact E.orthogonal x
  rw [hk,map_add,map_smul,hh,smul_zero,zero_add,show
    ContinuousLinearMap.adjoint E.axes.toContinuousLinearMap (E.axes y) = y
      from DFunLike.congr_fun E.axes.adjoint_comp_self y]
  exact hy

end Ortho

end Rays

end RobustWave
