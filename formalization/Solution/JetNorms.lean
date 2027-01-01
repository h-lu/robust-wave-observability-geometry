module

public import Solution.NormGrades

/-! Polynomial estimates for the norm of the full two-jet and for the first derivative of a scalar observation. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool}

open StarFront
variable {e : ℤ} {c : Bool} {f : ι → Flat d → ℝ}

theorem grad_bound (hf : Jets T e c f) :
    Grade W e c (fun i ↦ ‖grad (f i) (T.atPt i)‖) :=
  norm_flat (hf.next (1,0)).value (fun j ↦ (hf.next (0,axis j)).value)

theorem der_bound (hf : Jets T e c f) :
    Grade W e c (fun i ↦ ‖fderiv ℝ (f i) (T.atPt i)‖) :=
  norm_op fun v ↦ norm_real (hf.next v).value

theorem bend_bound (hf : Jets T e c f) :
    Grade W e c (fun i ↦ ‖bend (f i) (T.atPt i)‖) := by
  have h (v : Flat d) := grad_bound (hf.next v)
  apply grade_mono ((h (1,0)).add (Grade.sum (s:=Finset.univ) (fun j _ ↦ h (0,axis j))))
  filter_upwards with i
  rw [abs_of_nonneg (norm_nonneg _),Pi.add_apply,Finset.sum_apply]
  apply le_trans _ (le_abs_self _)
  apply (op_bound _).trans
  simp [dir_eq,bend_eval,axis,ite_smul]

theorem jet_bound (hf : Jets T e c f) :
    Grade W e c (fun i ↦ ‖jet (f i) (T.atPt i)‖) :=
  norm_pair (norm_pair (norm_real hf.value) (grad_bound hf)) (bend_bound hf)

theorem sample_bound {H : ι → Flat d → ℝ}
    (hf : Jets T 1 false f) (hw : T.get H =ᶠ[R.l] W.val) :
    Poly R (fun i ↦ ‖samples (f i) (H i) (T.atPt i)‖) := by
  apply (jet_bound hf).poly.congr
  filter_upwards [W.pos,hw] with i hp hi
  change H i (T.atPt i) = W.val i at hi
  simp [samples,norm_smul,normalized,hi,abs_of_pos hp,div_eq_inv_mul]

namespace Test
variable (h : Test T Q)
variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

variable {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P))
include hu

include h
theorem samples_poly : Poly R (fun i ↦ ‖(Q i).sampleAt (T.atPt i) (u i)‖) :=
  sample_bound (h.trial hw hu) hw
end Test

end Packet

end RobustWave
