module

public import Solution.ScalarStart

/-! The componentwise estimate for smooth fields, summed in the frozen Euclidean norm with constants independent of the number of components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Aperture
open Real
open scoped FourierTransform
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ξ η x : Vec d} {b t : ℝ} {Ω K S : Set (Vec d)}
    {f g : Vec d → ℂ} {u v : ℝ × Vec d → ℂ}
open Layers Layer
variable {e : Vec d} {z : ℝ × Vec d} {r a s m ρ : ℝ}
open Beam
namespace Cut
variable (C : Cut Ω K b) {p : Vec d}


variable {n : ℕ} {w : ℝ × Vec d → Vec n} {A : ℝ}
local notation "Reg" => ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Vec d)) 𝓘(ℝ,Vec n) ∞

theorem scalar_pde (Ω : Set (Vec d)) {f : ℝ × Vec d → ℝ} (hf : Sm f) (z : ℝ × Vec d) :
    scalarBox f z = Lorentz.box (flat Ω) f z := by
  have hv : Sm (fun y ↦ f (z.1,y)) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [Lorentz.box,spaceLap,scalar_lap Ω hv]
  rfl

theorem project_smooth (hw : Reg w) (i : Fin n) : Sm (compReal i w) := by
  have h := RellichField.component hw i
  simpa +instances [← modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    contMDiff_iff_contDiff] using h

theorem through_component (hw : Reg w) (i : Fin n) (z : ℝ × Vec d) :
    ‖box (cx (compReal i w)) z‖^2 = (waveOp (flat Ω) w z i)^2 := by
  rw [box_cx (project_smooth hw i),cx,scalar_pde Ω (project_smooth hw i),
    Lorentz.box_component _ hw,Complex.norm_real,Real.norm_eq_abs,sq_abs,neg_sq]

theorem scalar_component (h : C.ScalarControl A) (hw : Reg w) (i : Fin n) :
    (∫ z, w z i ^2 ∂C.start) ≤
      A * ((∫ z, waveOp (flat Ω) w z i ^2 ∂μ Ω b) + ∫ z, w z i ^2 ∂ob Ω K b) := by
  have hh := h.2 _ (cx_reg (project_smooth hw i))
  simp only [through_component (Ω := Ω) hw,cx,compReal_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  exact hh

theorem sq_vec (hΩ : SmoothDomain Ω) {ν : Measure (ℝ × Vec d)} (hν : ν ≤ μ Ω b)
    (hw : Continuous w) :
    (∫ z, ‖w z‖^2 ∂ν) = ∑ i, ∫ z, w z i ^2 ∂ν := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine integral_finsetSum _ fun i _ ↦ ?_
  exact (hΩ.admissible.slab_int b (((axial i).continuous.comp hw).pow 2)).mono_measure hν

theorem vector_start (hΩ : SmoothDomain Ω) (h : C.ScalarControl A) (hw : Reg w) :
    (∫ z, ‖w z‖^2 ∂C.start) ≤
      A * ((∫ z, ‖waveOp (flat Ω) w z‖^2 ∂μ Ω b) + ∫ z, ‖w z‖^2 ∂ob Ω K b) := by
  rw [sq_vec hΩ (ν := C.start) (Measure.restrict_le_self) hw.continuous,
    sq_vec hΩ (ν := μ Ω b) le_rfl (hΩ.admissible.waveOp_reg hw).continuous,
    sq_vec hΩ (ν := ob Ω K b) (Measure.restrict_le_self) hw.continuous,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ C.scalar_component h hw i

theorem smooth_start (hΩ : SmoothDomain Ω) (h : C.ScalarControl A) (hw : Reg w) :
    Lorentz.mass (flat Ω) b false w (C.early ×ˢ (flat Ω).D) ≤
      A * Lorentz.cost (flat Ω) b false (J b ×ˢ (Ω \ K)) ∅ 0 w := by
  have he := C.vector_start hΩ h hw
  simpa [Lorentz.mass,Lorentz.volumeDensity,Lorentz.cost,Lorentz.defect,Lorentz.excess,
    Lorentz.normalMass,max_eq_right (norm_nonneg _),ob,start,μ,add_comm] using he

end Cut

end Aperture

end RobustWave
