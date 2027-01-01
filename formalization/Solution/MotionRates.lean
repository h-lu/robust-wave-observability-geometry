module

public import Solution.UniformCost

/-! Uniform cost of the coefficient motion when the side weight has a polynomial reciprocal relative to the comparison weight. -/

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
namespace Test
variable (h : Test T Q)
include h

theorem motion {S : ι → Station P}
    (hn : ∀ᶠ i in R.l, (S i).near (Q i) (T.atPt i))
    (hv : Poly R (fun i ↦ (Q i).H (T.atPt i) / (Q i).side (T.atPt i))) :
    Poly R (fun i ↦ (Q i).motionCost (T.atPt i) (S i)) := by
  have hh : Poly R (fun i ↦ (Q i).H (T.atPt i) / (Q i).side (S i).c) := by
    apply ((Poly.const R (exp 1)).mul hv).mono
    filter_upwards [h.active,hn] with i hi ha
    rw [abs_of_pos (div_pos ((Q i).H_pos hi) ((Q i).side_pos _)),Pi.mul_apply]
    apply le_trans _ (le_abs_self _)
    rw [←mul_div_assoc,div_le_div_iff₀ ((Q i).side_pos _) ((Q i).side_pos _)]
    linarith only [mul_le_mul_of_nonneg_left ha.reverse ((Q i).H_pos hi).le]
  have hr : Poly R (fun i ↦ ((S i).pencil (Q i)).r⁻¹) := by
    apply ((Poly.const R 100).mul (h.width_poly (hn.mono fun _ hi ↦ hi.tube))).congr
    exact Eventually.of_forall fun i ↦ by simp [Station.pencil]
  have hg := (Poly.const R 5).mul ((hr.add (Poly.const R 4)).pow 4)
  exact (Poly.const R (2+3*(d:ℝ))).mul ((Poly.const R 10).mul (hg.mul ((Poly.const R 2).mul hh)))

variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

theorem sample_uniform :
    Affordable R (fun i K ↦ ∀ u ∈ cube (Index P), ‖(Q i).sampleAt (T.atPt i) u‖ ≤ K) :=
  h.thin.uniform_le (fun _ hu ↦ h.samples_poly hw hu)

theorem good {S : ι → Station P}
    (hn : ∀ᶠ i in R.l, S i ∈ (Q i).localSet (T.atPt i) ∧ (S i).near (Q i) (T.atPt i))
    (hv : Poly R (fun i ↦ (Q i).H (T.atPt i) / (Q i).side (T.atPt i))) :
    Affordable R (fun i K ↦ Good K ((Q i).readAt (T.atPt i))) := by
  have hc := h.motion (hn.mono fun _ hi ↦ hi.2) hv
  obtain ⟨a,ha,he⟩ := h.sample_uniform hw
  have hL := poly_max hc (poly_max (h.mass.pow 2) ha)
  have hf := (Poly.const R 13).mul (((Poly.const R 1).add (hL.pow 2)).add hL)
  refine ⟨_,poly_max (Poly.const R 10) (poly_max h.keys_card hf),?_⟩
  filter_upwards [h.active,hn,he] with i hi hh hb
  refine ⟨le_max_left ..,(Q i).control hi hh.1 hh.2 (L:=max ((Q i).motionCost _ (S i))
    (max ((Q i).N^2) (a i))) (le_max_left ..) ?_ ?_ ?_ ?_⟩
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact fun u hu ↦ (hb u hu).trans ((le_max_right ..).trans (le_max_right ..))
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact (le_max_right ..).trans (le_max_right ..)

end Test

end Packet

end RobustWave
