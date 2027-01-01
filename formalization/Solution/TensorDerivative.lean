module

public import Solution.TensorComponents

/-! Differentiate a multilinear tensor evaluated on varying vector fields. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Covariant

open Lorentz.Repair Rays.Waves Packet
open Function (update)
open ContinuousMultilinearMap
variable {d n k : ℕ}
local notation "E" => ℝ × Vec d
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "slot" => Lorentz.Repair.entry
local notation "ML" n:max => MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) ℝ
local notation "CT" n:max => ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ
variable {s t : ℝ} {v w : Fin n → ℝ × Vec d} {z u : ℝ × Vec d}
  {A H : (Fin n → ℝ × Vec d) → ℝ} {F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ}


def Regular (F : ℝ × Vec d → (Fin n → ℝ × Vec d) → ℝ) (z : ℝ × Vec d) :=
  (∀ᶠ y in 𝓝 z, Multi (F y)) ∧ ∀ v, SmAt (fun y ↦ F y v) z

namespace Regular
variable (h : Regular F z)
include h

theorem multi : Multi (F z) := h.1.self_of_nhds

theorem fixed (v : Fin n → E) :
    fderiv ℝ (fun y ↦ F y v) z u = fderiv ℝ (fun y ↦ represent (F y)) z u v := by
  have hd := (represent_smooth h.2).differentiableAt (by simp)
  have he : (fun y ↦ F y v) =ᶠ[𝓝 z] fun y ↦ represent (F y) v :=
    h.1.mono fun _ hi ↦ (hi.rep v).symm
  rw [he.fderiv_eq,(hd.hasFDerivAt.continuousMultilinear_apply_const v).fderiv]
  rfl

theorem variable_slots {V : Fin n → E → E} (hv : ∀ i, DifferentiableAt ℝ (V i) z) (u : E) :
    let w := fun i ↦ V i z
    fderiv ℝ (fun y ↦ F y (fun i ↦ V i y)) z u =
      fderiv ℝ (fun y ↦ F y w) z u + ∑ i, F z (update w i (fderiv ℝ (V i) z u)) := by
  intro w
  have hd := (represent_smooth h.2).differentiableAt (by simp)
  have he : (fun y ↦ F y (fun i ↦ V i y)) =ᶠ[𝓝 z] fun y ↦ represent (F y) (fun i ↦ V i y) :=
    h.1.mono fun _ hi ↦ (hi.rep _).symm
  rw [he.fderiv_eq,(hd.hasFDerivAt.continuousMultilinearMap_apply
    (fun i ↦ (hv i).hasFDerivAt)).fderiv,h.fixed]
  rw [_root_.add_apply,_root_.sum_apply]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ h.multi.rep _)

theorem differential :
    Multi (fun v : Fin (n+1) → E ↦ fderiv ℝ (fun y ↦ F y (Fin.tail v)) z (v 0)) := by
  let D := fderiv ℝ (fun y ↦ represent (F y)) z
  let T : CT (n+1) := D.uncurryLeft
  refine ⟨T.toMultilinearMap,fun v ↦ ?_⟩
  exact h.fixed _

end Regular

end Covariant

end RobustWave
