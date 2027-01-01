module

public import Solution.TrajectoryBounds

/-! Continuous linear extension of the normal derivative, initially defined on smooth Dirichlet trajectories, to all Cauchy data and square-integrable sources. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {F : ℝ → Lp (Vec n) 2 B.vol} {Z : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

namespace Traj
variable (f g : Traj hB n)


omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem trace_add : traceD B (f+g).field = traceD B f.field + traceD B g.field := by
  funext z
  have hf := field_reg_at (mem_chart_source (Vec d) z.2) (f.test z.1 |>.1 z.2)
  have hg := field_reg_at (mem_chart_source (Vec d) z.2) (g.test z.1 |>.1 z.2)
  exact DFunLike.congr_fun (hf.differentiableAt (by simp) |>.hasFDerivAt.add
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv _

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem trace_smul (r : ℝ) : traceD B (r • f).field = r • traceD B f.field := by
  funext z
  exact normalD_map B (r • ContinuousLinearMap.id ℝ (Vec n)) ((f.test z.1).1 z.2)

def wallMap (hB : Admissible B) (b : ℝ) (n : ℕ) :
    Traj hB n →ₗ[ℝ] Lp (Vec n) 2 (slab B.area b) where
  toFun f := (hB.traceD_memLp f.reg b).toLp _
  map_add' f g := by
    apply Lp.ext
    exact (hB.traceD_memLp (f+g).reg b).coeFn_toLp.trans
      ((Filter.EventuallyEq.of_eq (trace_add f g)).trans
        (((hB.traceD_memLp f.reg b).coeFn_toLp.add
          (hB.traceD_memLp g.reg b).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' r f := by
    apply Lp.ext
    exact (hB.traceD_memLp (r • f).reg b).coeFn_toLp.trans
      ((Filter.EventuallyEq.of_eq (trace_smul f r)).trans
        (((hB.traceD_memLp f.reg b).coeFn_toLp.const_smul r).symm.trans
          (Lp.coeFn_smul _ _).symm))

def normalOp (hB : Admissible B) (b : ℝ) (n : ℕ) :
    CauchyData hB b n →L[ℝ] Lp (Vec n) 2 (slab B.area b) :=
  (wallMap hB b n).extendOfNorm (data hB b n)

theorem normalOp_smooth (hb : 0 < b) :
    normalOp hB b n (data hB b n f) = wallMap hB b n f := by
  obtain ⟨R⟩ := hB.rellich_field
  refine LinearMap.extendOfNorm_eq (dense_data b) ⟨wallCost R b,fun u ↦ ?_⟩ f
  exact (l2_eq_norm (hB.traceD_memLp u.reg b)).symm.le.trans (u.wall_bound R hb)

theorem normalOp_ae (hb : 0 < b) :
    normalOp hB b n (data hB b n f) =ᵐ[slab B.area b] traceD B f.field := by
  rw [f.normalOp_smooth hb]
  exact (hB.traceD_memLp f.reg b).coeFn_toLp

theorem normalOp_bound (R : RellichField B) (hb : 0 < b) (d₀ : CauchyData hB b n) :
    ‖normalOp hB b n d₀‖ ≤ wallCost R b * ‖d₀‖ := by
  refine LinearMap.norm_extendOfNorm_apply_le (dense_data b) _ (fun u ↦ ?_) d₀
  exact (l2_eq_norm (hB.traceD_memLp u.reg b)).symm.le.trans (u.wall_bound R hb)

end Traj

end RobustWave
