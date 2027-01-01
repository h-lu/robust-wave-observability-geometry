module

public import Solution.Gate

/-! Endpoint evaluation of the flux identity. Only the cutoff support is used to evaluate the travelling profile. -/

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


def localize (χ : Vec d → ℝ) (u : ℝ × Vec d → ℂ) := spatial χ * u

theorem localize_strip (hu : Sm u) : Strip (localize C.χ u) :=
  (spatial_strip C.reg C.comp).mul hu

theorem gate_flux (e p : Vec d) (ρ : ℝ) (u : ℝ × Vec d → ℂ) {q : ℝ}
    (hq : ∀ x ∈ tsupport C.χ, C.gate e p =ᶠ[𝓝 (covector e (t,x))] fun _ ↦ q)
    (x : Vec d) :
    flux (1,0) (C.test e p ρ) u (t,x) = (q : ℂ)*signal ρ (covector e (t,x)) *
      (localize C.χ (D (1,0) u) (t,x) - (ρ : ℂ)*Complex.I*localize C.χ u (t,x)) := by
  simp only [flux,Pi.sub_apply,Pi.mul_apply,test_time,wave_D (C.gate_reg _ _)]
  by_cases hx : x ∈ tsupport C.χ
  · have hd := (hq x hx).deriv_eq
    simp only [test,Pi.mul_apply,ray,Function.comp_apply,waveProfile,cx,localize,
      (hq x hx).self_of_nhds,hd,deriv_const]
    push_cast
    ring
  simp [test,localize,spatial,image_eq_zero_of_notMem_tsupport hx]

theorem Slice.osc_int (hf : Slice f) (ξ : Vec d) : Integrable (fun x ↦ osc ξ x * f x) :=
  ((osc_reg ξ).continuous.mul hf.reg.continuous).integrable_of_hasCompactSupport
    (show HasCompactSupport (osc ξ * f) from hf.supp.mul_left)

def amp (u : ℝ × Vec d → ℂ) (t : ℝ) (ξ : Vec d) :=
  𝓕 (part (localize C.χ u) t) ξ

theorem flux_early (hu : Sm u) (ht : t ∈ C.early) (ha : aligned e ξ ρ)
    (hp : p ∈ tsupport C.χ) :
    (∫ x, flux (1,0) (C.test e p ρ) u (t,x)) =
      phase ρ t * (C.amp (D (1,0) u) t ξ - (ρ : ℂ)*Complex.I*C.amp u t ξ) := by
  have hi := Slice.osc_int ((C.localize_strip hu).slice t) ξ
  have hj := Slice.osc_int ((C.localize_strip (D_reg hu (1,0))).slice t) ξ
  rw [amp,amp,osc_fourier,osc_fourier,← integral_const_mul ((ρ:ℂ)*Complex.I),
    ← integral_sub hj (hi.const_mul _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [C.gate_flux e p ρ u (fun _ hx ↦ C.gate_early ha.1 hp ht hx),ha.phase_eq]
  simp only [part,Complex.ofReal_one]
  ring

theorem source_initial (hu : Sm u) (ht : t ∈ C.early) (ha : aligned e ξ ρ)
    (hp : p ∈ tsupport C.χ) (hm : ∀ x ∈ tsupport C.χ, ⟪e,x⟫ ≤ ⟪e,p⟫) :
    (∫ s in Icc t b, ∫ x, source (C.test e p ρ) u (s,x)) =
      phase ρ t * (C.amp (D (1,0) u) t ξ - (ρ : ℂ)*Complex.I*C.amp u t ξ) := by
  rw [source_flux (C.test_strip _ _ _) hu (C.early_sub ht),C.flux_early hu ht ha hp]
  simp [C.gate_flux e p ρ u (fun _ hx ↦ C.gate_late hm hx)]

end Cut

end Aperture

end RobustWave
