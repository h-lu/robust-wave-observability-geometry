module

public import Solution.RingBox

/-! Cartesian formulas for the scalar box, time translation, regularity and locality. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Layers
open Layer Real
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {i j : Fin d} {x y a : Vec d} {t b L P A B M T D : ℝ}
    {u v : Cyl → ℝ} {p : Tone} {f g : ℝ × Vec d → ℝ} {z : ℝ × Vec d}

theorem space_carries (t : ℝ) (v : Vec d) :
    Carries (fun x ↦ (t,x)) v (0,v) := by
  refine ⟨by fun_prop,fun x ↦ ?_⟩
  erw [((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv]
  rfl

theorem time_carries (x : Vec d) : Carries (fun t : ℝ ↦ (t,x)) 1 (1,0) := by
  refine ⟨by fun_prop,fun t ↦ ?_⟩
  erw [((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t)).fderiv]
  rfl

theorem scalar_formula (hf : Sm f) (z : ℝ × Vec d) :
    scalarBox f z = (∑ i : Fin d, δ₂ (0,axis i) (0,axis i) f z) -
      δ₂ (1,0) (1,0) f z := by
  unfold scalarBox
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ (space_carries z.1 (axis i)).second hf.contDiffAt
  · exact (time_carries z.2).second hf.contDiffAt

theorem scalar_reg (hf : Sm f) : Sm (scalarBox f) := by
  rw [funext (scalar_formula hf)]
  exact (ContDiff.sum fun _ _ ↦ δ_reg (δ_reg hf _) _).sub (δ_reg (δ_reg hf _) _)

theorem scalar_period (hf : Sm f) (h : Function.Periodic f (P,0)) :
    Function.Periodic (scalarBox f) (P,0) := by
  intro z
  rw [scalar_formula hf,scalar_formula hf]
  simp only [δ₂,δ_period (δ_period h _) _ _]

theorem second_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {g : E → ℝ} (he : g =ᶠ[𝓝 x] 0) (v : E) : δ₂ v v g x = 0 := by
  have hh : δ v g =ᶠ[𝓝 x] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp [δ,hy]
  simp [δ₂,δ,hh.fderiv_eq]

theorem scalar_zero (hf : Sm f) (he : f =ᶠ[𝓝 z] 0) : scalarBox f z = 0 := by
  rw [scalar_formula hf]
  simp [second_zero he]

end Layers

end RobustWave
