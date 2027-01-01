module

public import Solution.NullProfile

/-! A smooth travelling cutoff which is identically one near every early slice of the localized field and zero near the terminal slice. -/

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


def gate (e p : Vec d) (s : ℝ) :=
  smoothTransition ((b + s - ⟪e,p⟫ - C.δ) / C.δ)

theorem gate_reg (e p : Vec d) : Sm (C.gate e p) :=
  smoothTransition.contDiff.comp (show Sm (fun s : ℝ ↦ (b+s-⟪e,p⟫-C.δ)/C.δ) by fun_prop)

theorem gate_early (he : ‖e‖ = 1) (hp : p ∈ tsupport C.χ) (ht : t ∈ C.early)
    (hx : x ∈ tsupport C.χ) :
    C.gate e p =ᶠ[𝓝 (covector e (t,x))] fun _ ↦ 1 := by
  have h := (real_inner_le_norm e (p-x))
  rw [inner_sub_right,he,one_mul,← dist_eq_norm] at h
  have hd := h.trans (Metric.dist_le_diam_of_mem C.comp.isBounded hp hx)
  have hg : ⟪e,p⟫ + 2*C.δ - b < covector e (t,x) := by
    rw [covector_apply]
    dsimp only
    linarith [ht.2,C.gap,C.pos]
  filter_upwards [lt_mem_nhds hg] with y hy
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ C.pos]
  linarith

theorem gate_late (hm : ∀ x ∈ tsupport C.χ, ⟪e,x⟫ ≤ ⟪e,p⟫)
    (hx : x ∈ tsupport C.χ) :
    C.gate e p =ᶠ[𝓝 (covector e (b,x))] fun _ ↦ 0 := by
  have hg : covector e (b,x) < ⟪e,p⟫ + C.δ - b := by
    rw [covector_apply]
    dsimp only
    linarith [hm x hx,C.pos]
  filter_upwards [gt_mem_nhds hg] with y hy
  apply smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) C.pos.le

def spatial (χ : Vec d → ℝ) (z : ℝ × Vec d) : ℂ := χ z.2

theorem spatial_reg {χ : Vec d → ℝ} (hχ : Sm χ) : Sm (spatial χ) :=
  (cx_reg hχ).comp contDiff_snd

theorem spatial_strip {χ : Vec d → ℝ} (hχ : Sm χ) (hs : IsCompact (tsupport χ)) :
    Strip (spatial χ) :=
  ⟨spatial_reg hχ,_,hs,fun _ _ hx ↦ by simp [spatial,image_eq_zero_of_notMem_tsupport hx]⟩

theorem spatial_der {χ : Vec d → ℝ} (hχ : Sm χ) (w : ℝ × Vec d) :
    D w (spatial χ) = spatial (Layer.δ w.2 χ) := by
  funext z
  change fderiv ℝ (cx χ ∘ Prod.snd) z w = _
  rw [fderiv_comp _ ((cx_reg hχ).differentiable (by simp) _) differentiableAt_snd,fderiv_snd]
  exact congrFun (D_cx hχ w.2) z.2

theorem spatial_time {χ : Vec d → ℝ} (hχ : Sm χ) :
    D (1,0) (spatial χ) = 0 := by
  rw [spatial_der hχ]
  funext z
  simp [spatial]

def test (e p : Vec d) (ρ : ℝ) := spatial C.χ * ray e (waveProfile (C.gate e p) ρ)

theorem test_strip (e p : Vec d) (ρ : ℝ) : Strip (C.test e p ρ) :=
  (spatial_strip C.reg C.comp).mul (ray_reg e (wave_reg (C.gate_reg _ _) _))

theorem test_time (e p : Vec d) (ρ : ℝ) (z : ℝ × Vec d) :
    D (1,0) (C.test e p ρ) z =
    - spatial C.χ z * deriv (waveProfile (C.gate e p) ρ) (covector e z) := by
  rw [test,D_mul (spatial_reg C.reg) (ray_reg e (wave_reg (C.gate_reg _ _) _)),spatial_time C.reg]
  simp [ray_D (wave_reg (C.gate_reg _ _) _),cov_time]

end Cut

end Aperture

end RobustWave
