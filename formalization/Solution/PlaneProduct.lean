module

public import Solution.PlaneEndpoints

/-! Spatial Laplacian and first-order commutator of a travelling null wave with the spatial multiplier. -/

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


def lapl (χ : Vec d → ℝ) (x : Vec d) :=
  ∑ i, Layer.δ (axis i) (Layer.δ (axis i) χ) x

def proj (χ : Vec d → ℝ) (e x : Vec d) :=
  ∑ i, Layer.δ (axis i) χ x * e i

theorem spatial_box {χ : Vec d → ℝ} (hχ : Sm χ) (z : ℝ × Vec d) :
    box (spatial χ) z = ↑(lapl χ z.2) := by
  rw [box,spatial_time hχ]
  simp only [spatial_der hχ,spatial_der (δ_reg hχ _),spatial,lapl]
  push_cast
  simp [D]

theorem box_test (he : ‖e‖ = 1) (p : Vec d) (ρ : ℝ) (z : ℝ × Vec d) :
    box (C.test e p ρ) z = ↑(lapl C.χ z.2) * waveProfile (C.gate e p) ρ (covector e z) +
      2 * ↑(proj C.χ e z.2) * deriv (waveProfile (C.gate e p) ρ) (covector e z) := by
  have hh := wave_reg (C.gate_reg e p) ρ
  rw [test,box_mul (spatial_reg C.reg) (ray_reg _ hh),ray_box hh he,
    spatial_box C.reg,spatial_time C.reg]
  simp only [spatial_der C.reg,ray_D hh,cov_space,spatial,proj,Pi.zero_apply,
    zero_mul,mul_zero,add_zero,sub_zero,← mul_assoc,← Finset.sum_mul]
  push_cast
  simp only [ray,Function.comp_apply]

theorem off_proj (e : Vec d) (hx : C.ψ x ≠ 1) :
    lapl C.χ x = 0 ∧ proj C.χ e x = 0 := by
  obtain ⟨c,h⟩ := C.localization _ hx
  have hh (i : Fin d) : Layer.δ (axis i) C.χ =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp [Layer.δ,hy.fderiv_eq]
  have hd (i : Fin d) : Layer.δ (axis i) (Layer.δ (axis i) C.χ) x = 0 := by
    change fderiv ℝ (Layer.δ (axis i) C.χ) x (axis i) = 0
    simp [(hh i).fderiv_eq]
  simp [lapl,proj,hd,fun i ↦ (hh i).self_of_nhds]

def front (q : ℝ × Vec d × Vec d) (x : Vec d) :=
  C.gate q.2.1 q.2.2 (covector q.2.1 (q.1,x))

def slope (q : ℝ × Vec d × Vec d) (x : Vec d) :=
  deriv (C.gate q.2.1 q.2.2) (covector q.2.1 (q.1,x))

def low (q : ℝ × Vec d × Vec d) (x : Vec d) :=
  -(C.front q x * lapl C.χ x) - 2*C.slope q x*proj C.χ q.2.1 x

def high (q : ℝ × Vec d × Vec d) (x : Vec d) :=
  2*C.front q x*proj C.χ q.2.1 x

theorem source_value (ha : aligned e ξ ρ) (p : Vec d) (u : ℝ × Vec d → ℂ)
    (s : ℝ) (x : Vec d) :
    source (C.test e p ρ) u (s,x) = phase ρ s * osc ξ x *
      (↑(C.front (s,e,p) x) * localize C.χ (box u) (s,x) +
       ↑(C.low (s,e,p) x) * localize C.ψ u (s,x) +
       (ρ:ℂ)*Complex.I * (↑(C.high (s,e,p) x) * localize C.ψ u (s,x))) := by
  simp only [source,Pi.sub_apply,Pi.mul_apply,C.box_test ha.1,wave_D (C.gate_reg _ _)]
  simp only [test,Pi.mul_apply,waveProfile,ray,Function.comp_apply,cx,ha.phase_eq,localize,spatial,
    low,high,slope,front]
  by_cases hx : C.ψ x = 1
  · rw [hx]
    push_cast
    ring
  obtain ⟨h₁,h₂⟩ := C.off_proj e hx
  rw [h₁,h₂]
  push_cast
  ring

end Cut

end Aperture

end RobustWave
