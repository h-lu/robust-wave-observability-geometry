module

public import Solution.PlaneMass

/-! Scalar flux estimate in the frozen volume convention. Its residual is the complex form of the actual flat wave operator. -/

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

local notation "λ₀" => Measure.prod (volume : Measure ℝ) (volume : Measure (Vec d))

def μ (Ω : Set (Vec d)) (b : ℝ) := slab (flat Ω).vol b
def ob (Ω K : Set (Vec d)) (b : ℝ) := (μ Ω b).restrict (J b ×ˢ (Ω \ K))
def start := (μ Ω b).restrict (C.early ×ˢ (flat Ω).D)


theorem measure_start (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (hu : Sm u) :
    (∫ z, ‖u z‖^2 ∂C.start) ≤ (∫ t in C.early, ∫ x, ‖localize C.χ u (t,x)‖^2) +
      ∫ z, ‖u z‖^2 ∂ob Ω K b := by
  have hi := hΩ.admissible.slab_int b (hu.continuous.norm.pow 2)
  rw [slab_open] at hi
  rw [start,ob,μ,C.early_open,exterior_open]
  exact C.early_sub_mass hK hk hu hi

theorem mass_force (hΩ : SmoothDomain Ω) (hu : Sm u) :
    mass (C.forcing u) b ≤ ∫ z, ‖box u z‖^2 ∂μ Ω b := by
  have hi := hΩ.admissible.slab_int b ((box_reg hu).continuous.norm.pow 2)
  rw [slab_open] at hi
  rw [μ,slab_open]
  exact mass_sub C.range C.support (C.forcing_strip hu) hi

theorem mass_outside (hΩ : SmoothDomain Ω) (hu : Sm u) :
    mass (C.outside u) b ≤ ∫ z, ‖u z‖^2 ∂ob Ω K b := by
  have hi := hΩ.admissible.slab_int b (hu.continuous.norm.pow 2)
  rw [slab_open] at hi
  rw [ob,μ,exterior_open]
  exact mass_sub C.bounds C.outer (C.outside_strip hu)
    (IntegrableOn.mono_set hi (prod_mono Subset.rfl sdiff_subset))

def ScalarControl (A : ℝ) := 0 < A ∧ ∀ u : ℝ × Vec d → ℂ, Sm u →
    (∫ z, ‖u z‖^2 ∂C.start) ≤
      A * ((∫ z, ‖box u z‖^2 ∂μ Ω b) + ∫ z, ‖u z‖^2 ∂ob Ω K b)

theorem scalar_control (hΩ : SmoothDomain Ω) (hK : IsCompact K) (hk : K ⊆ Ω) :
    ∃ A, C.ScalarControl A := by
  have : Nontrivial (Vec d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa using (show 0 < d from lt_of_lt_of_le (by decide) hΩ.1))
  obtain ⟨A,hA,ha⟩ := C.early_control
  have hp : 0 ≤ volume.real C.early := measureReal_nonneg
  refine ⟨volume.real C.early * A + 1,by positivity,?_⟩
  intro u hu
  let L := (∫ z, ‖box u z‖^2 ∂μ Ω b) + ∫ z, ‖u z‖^2 ∂ob Ω K b
  have hi : Integrable (fun t ↦ ∫ x, ‖localize C.χ u (t,x)‖^2) (volume.restrict C.early) :=
    (Integrable.integral_prod_left ((C.localize_strip hu).square b)).mono_measure
      (Measure.restrict_mono C.early_sub le_rfl)
  have he : (∫ t in C.early, ∫ x, ‖localize C.χ u (t,x)‖^2) ≤
      ∫ _t in C.early, A*L := by
    refine integral_mono_ae hi (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet C.early from measurableSet_Icc)] with t ht
    exact (ha u hu t ht).trans (mul_le_mul_of_nonneg_left
      (add_le_add (C.mass_force hΩ hu) (C.mass_outside hΩ hu)) hA)
  rw [setIntegral_const,smul_eq_mul] at he
  refine (C.measure_start hΩ hK hk hu).trans ((add_le_add_left he _).trans ?_)
  have hf : 0 ≤ ∫ z, ‖box u z‖^2 ∂μ Ω b := integral_nonneg fun _ ↦ sq_nonneg _
  unfold L
  linarith

end Cut

end Aperture

end RobustWave
