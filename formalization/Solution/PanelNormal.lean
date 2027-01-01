module

public import Solution.ColumnDefect
public import Solution.PhysicalFrame

/-! The defect of the Dirichlet product determines the normal derivative of the quotient at the wall. -/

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
open Divide Optics Waves Lorentz.Repair
open scoped Classical
local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)
local notation:max "Reg" n:max => ContMDiff (Iₛ n) 𝓘(ℝ,ℝ) ∞
variable {r : X → ℝ} {f : ℝ × X → ℝ} {A : MassLaw d X}
  {a b z : Site d} {ξ : Vec d} {u₀ : ℝ × X} {D : Beam d}

namespace Scene
variable (C : Scene B r f A)
open Measurement
open Select (ColumnIndex)
namespace Panel
variable {C} (P : C.Panel) {k m σ τ : ℝ} {i : ColumnIndex d} {w₀ : Bool}
  {g h : Site d → ℝ} {q : ℝ × X} {a₀ : Guide.Setup d}
variable [IsManifold (Iₑ d) ∞ X] [T2Space X]


variable {P} {w₁ V : ℝ × X → ℝ}

omit [T2Space X] [IsManifold (Iₑ d) ∞ X] in
theorem gradients (hq : q ∈ P.outer) (he : r q.2 = 0) :
    diff P.U.normal (localField C.p (fixed r)) (coord C.p q) = -1 ∧
      P.U.face.first (localField C.p (fixed r)) (coord C.p q) = 0 := by
  have hx : fixed C.H (coord C.p q) = 0 := (P.factor_eq hq).trans he
  have hy := (P.smooth _ hq.2).axes.self_of_nhds hx
  have hh := local_factor hq
  rw [(diff_congr _ hh).eq_of_nhds,(P.U.face.first_congr hh).eq_of_nhds]
  refine ⟨hy.1,slots fun i ↦ ?_⟩
  rw [P.U.face.first_eq,hy.2,map_zero]

theorem normal (hq : q ∈ P.outer) (he : r q.2 = 0) (hw : Local (d:=d) w₁ q) :
    diff P.U.normal (localField C.p w₁) (coord C.p q) =
      (1/2:ℝ) * (w₁ q * Lorentz.box B (fixed r) q - defect B (fixed r * w₁) V q) := by
  have hr : Local (d:=d) (fixed r) q := Local.of_reg C.factor.fixed_reg
  obtain ⟨ht,hg⟩ := gradients hq he
  have hf : fixed r q = 0 := he
  rw [defect,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,hr.mul_wave hw,hf,
    P.U.restrict hr hw hq.1 (P.smooth _ hq.2).aligned.self_of_nhds,ht,hg]
  simp [Select.form]

end Panel
end Scene

end Rays

end RobustWave
