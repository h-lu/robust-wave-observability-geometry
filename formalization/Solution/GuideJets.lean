module

public import Solution.GuideLocks

/-! Quantitative approximation of the model jets at moving centers, including exact transverse normalization on the boundary. -/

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
variable (U : Ortho.Basis B C.p C.o.2 C.ρ)
open Select (Pencil RayIndex ToneIndex ColumnIndex)
namespace Guide
variable {C U} (G : C.Guide U) {k m : ℝ} {i : ColumnIndex d} {j : RayIndex d} {w₀ : Bool}
variable [IsManifold (Iₑ d) ∞ X] (hB : Admissible B)
include hB


theorem direct_error (i : ColumnIndex d) :
    Tendsto (fun a ↦ a.k^10 • (U.full.sample (a.k^24)⁻¹
      (unitCost C U false a.z (G.shot false i a)) ((G.shot false i a).wave C.T) a.z -
      Select.Screen.trim LinearIsometry.id (Select.Screen.model (G.pencil a.z a.k) i)))
      (near C) (𝓝 0) := by
  apply ((G.fast hB false i).scaled (G.plain hB i) (ratio i.1.2) one_ne_zero
    (G.factor_limit hB i)).congr'
  filter_upwards [G.length_eq false i] with a ha
  rw [ha,G.model]; rfl

theorem wall_error (hw : C.wall) (i : ColumnIndex d) :
    Tendsto (fun a ↦ a.k^10 • (U.face.sample (a.k^24)⁻¹
      (unitCost C U true a.z (G.shot true i a)) (C.divided (G.shot true i a)) a.z -
      Select.Screen.trim U.axis.axes (Select.Screen.model (G.pencil a.z a.k) i)))
      (edge C) (𝓝 0) := by
  have ht : Fast (edge C) (G.shot true i) Setup.z C.T := by
    obtain ⟨hl,hv,hh,⟨z,hz⟩,⟨M,hm⟩,hc⟩ := G.fast hB true i
    exact ⟨hl.mono_left edge_le,hv.filter_mono edge_le,hh.filter_mono edge_le,
      ⟨z,hz.mono_left edge_le⟩,⟨M,hm.filter_mono edge_le⟩,hc.filter_mono edge_le⟩
  have hh := ht.reflected (G.return_fast hB hw i) (C.normal_reg U)
    ((G.incident hB i).filter_mono edge_le) (G.reflected hB hw i) (ratio i.1.2)
    ((G.twin hB hw i).mono fun a he ↦ C.difference U _ he) jump_ne
    ((G.jump_tend hB i).mono_left edge_le)
  apply hh.congr'
  filter_upwards [((G.paired hB true i).eventually (C.face_read U hB hw)).filter_mono edge_le,
    (G.length_eq true i).filter_mono edge_le,wall] with a ha he hz
  rw [he,G.model,ha _ rfl hz,unitCost,ite_eq_left rfl,neg_neg,Scene.raw,ite_eq_left hw]
  rfl

omit hB [IsManifold (Iₑ d) ∞ X] in
theorem accurate {n : ℕ} {μ : Filter (Setup d)} (hμ : μ ≤ near C)
    {X₀ Y₀ : Setup d → Select.Jet n}
    (he : Tendsto (fun a ↦ a.k^10 • (X₀ a - Y₀ a)) μ (𝓝 0)) :
    ∀ᶠ a in μ, ‖X₀ a - Y₀ a‖ ≤ (a.k^10)⁻¹ := by
  filter_upwards [he.norm.eventually (gt_mem_nhds (by simp : ‖(0:Select.Jet n)‖ < 1)),
    ((large C).eventually (eventually_gt_atTop 0)).filter_mono hμ] with a ha hk
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hk _)] at ha
  rw [←one_div,le_div_iff₀' (by positivity)]
  exact ha.le

end Guide
end Scene

end Rays

end RobustWave
