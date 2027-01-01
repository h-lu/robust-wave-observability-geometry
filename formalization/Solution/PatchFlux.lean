module

public import Solution.PatchGram
public import Solution.UnitNormal

/-! Use the locally constant orientation of the flattening only for the vector density. The scalar area and volume factors remain positive in both orientations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X]
    [MeasurableSpace X] {B : Body (m+1) X}
local notation "V" => Vec (m+1)
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))

namespace Patch
variable (P : Patch B) {y : Vec (m+1)} {w : Vec m}

open scoped Matrix Matrix.Norms.Operator
def orient (y : V) : ℝ := if (jacRows P.e y).det < 0 then -1 else 1

def transport (Y : V → V) (y : V) := P.orient y • pullFlux P.e Y y

theorem orient_det (y : V) :
    P.orient y * (jacRows P.e y).det = |(jacRows P.e y).det| := by
  unfold orient
  split
  · next h => rw [abs_of_neg h,neg_one_mul]
  · next h => rw [abs_of_nonneg (not_lt.mp h),one_mul]

theorem jac_reg (hy : y ∈ P.e.source) :
    ContDiffAt ℝ ∞ (fun z ↦ (jacRows P.e z).det) y :=
  Matrix.contDiff_det.contDiffAt.comp y (smooth_mat (jacRows_reg (P.regE y hy)))

theorem transport_zero {Y : V → V} (h : Y (P.e y) = 0) : P.transport Y y = 0 := by
  unfold transport
  suffices pullFlux P.e Y y = 0 by rw [this,smul_zero]
  ext i
  simp [pullFlux_apply,h]

theorem transport_push (Y : V → V) (y : V) :
    fderiv ℝ P.e y (P.transport Y y) = |(jacRows P.e y).det| • Y (P.e y) := by
  rw [transport,map_smul,pullFlux_push,smul_smul,P.orient_det]

theorem transport_wall (hy : y ∈ P.e.source) (Y : V → V) :
    -(P.transport Y y 0) = |(jacRows P.e y).det| * fderiv ℝ P.ρ (P.e y) (Y (P.e y)) := by
  rw [← P.coord_deriv hy,P.transport_push,map_smul,smul_eq_mul]

variable [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]

theorem orient_const (hy : y ∈ P.e.source) : P.orient =ᶠ[𝓝 y] fun _ ↦ P.orient y := by
  have hc := (P.jac_reg hy).continuousAt
  rcases lt_or_gt_of_ne (P.jac_ne hy) with h|h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
    exact (ite_eq_left (show (jacRows P.e z).det < 0 from hz)).trans (ite_eq_left h).symm
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
    exact (ite_eq_right (not_lt.mpr (le_of_lt (show 0 < (jacRows P.e z).det from hz)))).trans
      (ite_eq_right (not_lt.mpr h.le)).symm

theorem transport_reg (hy : y ∈ P.e.source) {Y : V → V} (hY : ContDiffAt ℝ ∞ Y (P.e y)) :
    ContDiffAt ℝ ∞ (P.transport Y) y :=
  (contDiffAt_const.congr_of_eventuallyEq (P.orient_const hy)).smul
    (pullFlux_reg (P.regE y hy) hY)

theorem div_transport (hy : y ∈ P.e.source) {Y : V → V} (hY : ContDiffAt ℝ ∞ Y (P.e y)) :
    divCoord (P.transport Y) y = |(jacRows P.e y).det| * divCoord Y (P.e y) := by
  have h := P.orient_const hy
  unfold transport
  rw [divCoord_smul (differentiableAt_const _ |>.congr_of_eventuallyEq h)
    ((pullFlux_reg (P.regE y hy) hY).differentiableAt (by simp)),h.fderiv_eq,
    (hasFDerivAt_const (P.orient y) y).fderiv,zero_apply,add_zero,div_pullFlux (P.regE y hy) hY,← mul_assoc,P.orient_det]

theorem edge_factor (hw : w ∈ P.edgeSet) :
    areaFactor B P.edge w = areaFactor B P.ψ (wallIn m w) *
      normalScale B P.p P.ρ (P.e (wallIn m w)) := by
  rw [areaFactor,P.edge_det hw,Real.sqrt_mul (gram_pos B (P.immersion hw)).det_pos.le]
  rfl

theorem volume_cont (hB : Admissible B) : ContinuousOn (areaFactor B P.ψ) P.interiorSet := by
  intro y hy
  exact (((P.jac_reg hy.1).continuousAt.abs.mul
    ((hB.density_smooth (P.to_chart hy.1)).continuousAt.comp
      (P.regE _ hy.1).continuousAt)).continuousWithinAt).congr
    (fun _ hz ↦ P.volume_factor hz.1) (P.volume_factor hy.1)

theorem edge_cont (hB : Admissible B) : ContinuousOn (areaFactor B P.edge) P.edgeSet := by
  intro w hw
  have he := (P.regE _ hw).continuousAt
  have hh := ((P.jac_reg hw).continuousAt.abs.mul
    ((hB.density_smooth (P.to_chart hw)).continuousAt.comp he)).mul
    ((hB.scale_reg (P.to_chart hw) P.reg.contDiffAt (P.noncritical hw)).continuousAt.comp he)
  apply (hh.comp (wallIn m).continuous.continuousAt).continuousWithinAt.congr
  · intro v hv
    rw [P.edge_factor hv,P.volume_factor hv]
    rfl
  · rw [P.edge_factor hw,P.volume_factor hw]
    rfl

end Patch

end RobustWave
