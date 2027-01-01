module

public import Solution.NormalPlane

/-! The moving chart isometry takes a fixed normal axis to the actual outward unit vector. -/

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


structure Basis (B : Body d X) (p : X) (x : Vec d) (ρ : Vec d → ℝ) where
  axis : Plane (d-1) d
  F : Vec d → Vec d →L[ℝ] Vec d
  reg : Sm F
  metric : ∀ᶠ y in 𝓝 x, Iso B p y (F y) ∧ F y axis.normal = unitOut B p ρ y

theorem basis_exists [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
    (h : Optics.Launch B p x v ρ) : Nonempty (Basis B p x ρ) := by
  cases d with
  | zero => exact (by have := hB.1; omega)
  | succ n =>
    obtain ⟨V,hs,he⟩ := adapted hB h (n:=n) rfl
    refine ⟨⟨plane n,fun y ↦ basis (eval V y),basis_reg hs,?_⟩⟩
    filter_upwards [he] with y hy
    exact ⟨pair hy.1,(basis_axis _ 0).trans hy.2⟩

variable (A : Basis B p x ρ)

theorem Plane.inner (E : Plane n d) (a b : Vec d) :
    ⟪a,b⟫ = ⟪E.normal,a⟫*⟪E.normal,b⟫ +
    ⟪ContinuousLinearMap.adjoint E.axes.toContinuousLinearMap a,
      ContinuousLinearMap.adjoint E.axes.toContinuousLinearMap b⟫ := by
  conv_lhs => arg 3; rw [E.decomp b]
  rw [inner_add_right,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm a E.normal,mul_comm]
  rfl

theorem Basis.tangent [IsManifold (Iₑ d) ∞ X] (h : Optics.Launch B p x v ρ) :
    ∀ᶠ y in 𝓝 x, ∀ a, fderiv ℝ ρ y (A.F y (A.axis.axes a)) = 0 := by
  have hh : ∀ᶠ y in 𝓝 x, y ∈ (chartAt (Vec d) p).target := by
    apply (chartAt _ _).open_target.eventually_mem
    exact h.center
  filter_upwards [A.metric,hh,(h.smooth.continuous_fderiv
    (by simp)).continuousAt.eventually_ne h.normal] with y hy hy' hn a
  have he := hy.1 A.axis.normal (A.axis.axes a)
  rw [A.axis.orthogonal,hy.2,Optics.normal_apply B hy'] at he
  exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero (normalScale_pos B hy' hn).ne')

end Ortho

end Rays

end RobustWave
