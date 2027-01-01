module

public import Solution.RealSeries
public import Solution.TransportProfile

/-! Joint smoothness of the integrating primitives and their endpoint derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E × ℝ → ℝ}

def prim (F : E × ℝ → ℝ) (x : E × ℝ) := ∫ t in (0:ℝ)..x.2, F (x.1,t)

theorem prim_reg (h : Sm F) : Sm (prim F) := by
  let f := fun (x : E × ℝ) (r : ℝ) ↦ F (x.1,r*x.2)
  have hs : Sm (Function.uncurry f) :=
    h.comp (show Sm (fun x : (E × ℝ) × ℝ ↦ (x.1.1,x.2*x.1.2)) by fun_prop)
  have hi : ContDiffOn ℝ ∞ (fun x ↦ ∫ r in Ioc 0 1, f x r) univ :=
    ContDiffOn.parametric_integral isOpen_univ isCompact_Icc Ioc_subset_Icc_self
      hs.contDiffOn (by simp)
  have he : prim F = fun x ↦ x.2 • ∫ r in Ioc 0 1, f x r := by
    funext x
    have hh := intervalIntegral.smul_integral_comp_mul_add (fun t ↦ F (x.1,t))
      (a := 0) (b := 1) x.2 0
    rw [intervalIntegral.integral_of_le zero_le_one,mul_zero,zero_add,mul_one,add_zero] at hh
    simpa only [f,prim,add_zero,mul_comm x.2] using hh.symm
  rw [he]
  exact contDiff_snd.smul (contDiffOn_univ.mp hi)

theorem prim_deriv (h : Sm F) (x : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ prim F (x,t)) (F (x,s)) s := by
  have hc := h.continuous.comp ((continuous_const (y := x)).prodMk (continuous_id' (X := ℝ)))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem prim_zero (F : E × ℝ → ℝ) (x : E) : prim F (x,0) = 0 := by simp [prim]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prim_vanish {x : E} (h : ∀ t, F (x,t) = 0) (s : ℝ) : prim F (x,s) = 0 := by
  simp [prim,h]
end

end Rays.Waves

end RobustWave
