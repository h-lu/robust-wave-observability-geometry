module

public import Solution.PastedAction
public import Solution.RadialBound

/-! Transversality of the two velocity fields to the zero section along the entire local diagonal. -/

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


namespace Flight
variable {A : Flight B p x} {a c : Phase d} {z : View d}


def Prepared.center (h : A.Prepared y) : Flight B p y :=
  ⟨h.1.start,A.motion.V,A.motion.C,A.motion.lip,A.motion.smooth,by
    rintro b (rfl : b = (y,0))
    exact h.motion⟩

theorem Prepared.start_zero (h : A.Prepared y) : A.startV (y,y) = 0 := by
  rw [startV,h.aim]

theorem Prepared.end_zero (h : A.Prepared y) : A.endV (y,y) = 0 := by
  simp only [endV,h.aim,vel,h.still]

theorem Close.start_deriv (h : A.Close a) (c : Phase d) :
    fderiv ℝ A.startV a c = (fderiv ℝ A.aim a c).2 :=
  DFunLike.congr_fun (h.2.2.differentiableAt (by simp)).hasFDerivAt.snd.fderiv c

theorem Close.end_deriv (h : A.Close a) (c : Phase d) :
    fderiv ℝ A.endV a c = fderiv ℝ A.vel (A.aim a,1) (fderiv ℝ A.aim a c,0) := by
  have hd := (h.2.2.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (1:ℝ) a)
  exact DFunLike.congr_fun ((A.vel_reg.differentiable (by simp) _).hasFDerivAt.comp a hd).fderiv c

variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB

theorem Prepared.aim_deriv (h : A.Prepared y) (c : Phase d) :
    fderiv ℝ A.aim (y,y) c = (c.1,c.2-c.1) := by
  have he := h.2.2.self_of_nhds.end_df c
  rw [h.aim] at he
  change fderiv ℝ h.center.endMap (y,0) _ = _ at he
  simp only [h.center.end_df hB,Prod.ext_iff] at he
  exact Prod.ext he.1 (eq_sub_iff_add_eq.mpr (by rw [add_comm,←he.1]; exact he.2))

theorem Prepared.start_deriv (h : A.Prepared y) (c : Phase d) :
    fderiv ℝ A.startV (y,y) c = c.2 - c.1 := by
  rw [h.2.2.self_of_nhds.start_deriv,h.aim_deriv hB]

theorem Prepared.end_deriv (h : A.Prepared y) (c : Phase d) :
    fderiv ℝ A.endV (y,y) c = c.2 - c.1 := by
  rw [h.2.2.self_of_nhds.end_deriv,h.aim_deriv hB,h.aim]
  exact h.center.vel_origin hB zero_le_one (c.1,c.2-c.1)

theorem Prepared.start_surj (h : A.Prepared y) :
    Function.Surjective (fderiv ℝ A.startV (y,y)) :=
  fun v ↦ ⟨(0,v),by simp [h.start_deriv hB]⟩

theorem Prepared.end_surj (h : A.Prepared y) :
    Function.Surjective (fderiv ℝ A.endV (y,y)) :=
  fun v ↦ ⟨(0,v),by simp [h.end_deriv hB]⟩

end Flight

end Rays

end RobustWave
