module

public import Solution.CarrierBox

/-! Smooth profile variables for the Euclidean transport equations. The drift and inverse transverse scale are parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} 

open Aperture
abbrev Domain (d : ℕ) := ℝ × (ℝ × Vec d) × Vec d
abbrev Profile (d : ℕ) := Domain d → ℂ

variable {F G : Profile d} {x : Domain d}

def along (u : Flat d) (x : Domain d) : Domain d :=
  (x.2.1.1*u.1,0,u.2 - u.1 • x.2.1.2)
def derivP (u : Flat d) (F : Profile d) (x : Domain d) := D (along u x) F x
def squareP (F : Profile d) (x : Domain d) :=
  (∑ i, derivP (0,axis i) (derivP (0,axis i) F) x) - derivP (1,0) (derivP (1,0) F) x

def timeDir (d : ℕ) : Domain d := (1,0)
def integrate (F : Profile d) (x : Domain d) := ∫ s in (0:ℝ)..x.1, F (s,x.2)
def next (F : Profile d) (x : Domain d) := Complex.I * integrate (squareP F) x

theorem derivP_reg (h : Sm F) (u : Flat d) : Sm (derivP u F) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply (by unfold along; fun_prop)

theorem squareP_reg (h : Sm F) : Sm (squareP F) :=
  (ContDiff.sum fun _ _ ↦ derivP_reg (derivP_reg h _) _).sub (derivP_reg (derivP_reg h _) _)

theorem integrate_reg (h : Sm F) : Sm (integrate F) := by
  let f := fun (x : Domain d) (r : ℝ) ↦ F (r*x.1,x.2)
  have hs : Sm (Function.uncurry f) :=
    h.comp (show Sm (fun x : Domain d × ℝ ↦ (x.2*x.1.1,x.1.2)) by fun_prop)
  have hi : ContDiffOn ℝ ∞ (fun x ↦ ∫ r in Ioc 0 1, f x r) univ :=
    ContDiffOn.parametric_integral isOpen_univ isCompact_Icc Ioc_subset_Icc_self
      hs.contDiffOn (by simp)
  have he : integrate F = fun x ↦ x.1 • ∫ r in Ioc 0 1, f x r := by
    funext x
    have hh := intervalIntegral.smul_integral_comp_mul_add (fun t ↦ F (t,x.2))
      (a := 0) (b := 1) x.1 0
    rw [intervalIntegral.integral_of_le zero_le_one,mul_zero,zero_add,mul_one,add_zero] at hh
    simpa only [f,integrate,add_zero,mul_comm x.1] using hh.symm
  rw [he]
  exact contDiff_fst.smul (contDiffOn_univ.mp hi)

theorem next_reg (h : Sm F) : Sm (next F) :=
  contDiff_const.mul (integrate_reg (squareP_reg h))

theorem D_integrate (h : Sm F) (x : Domain d) : D (timeDir d) (integrate F) x = F x := by
  have hc := h.continuous.comp (continuous_id'.prodMk (continuous_const (y := x.2)))
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x.1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hs : HasDerivAt (fun t : ℝ ↦ (t,x.2)) (timeDir d) x.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const ..)
  have ha := (integrate_reg h).differentiable (by simp) (x.1,x.2)
  have ht := ha.hasFDerivAt.comp_hasDerivAt x.1 hs
  exact ht.unique hd

theorem D_next (h : Sm F) (x : Domain d) :
    D (timeDir d) (next F) x = Complex.I * squareP F x := by
  unfold next
  simp only [D_cmul (integrate_reg (squareP_reg h)),D_integrate (squareP_reg h)]

theorem squareP_local {a : ℂ} (he : F =ᶠ[𝓝 x] fun _ ↦ a) : squareP F x = 0 := by
  have hh (u : Flat d) : derivP u F =ᶠ[𝓝 x] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    simp [derivP,D,hy]
  simp [squareP,derivP,D,(hh _).fderiv_eq]

theorem next_local {a : ℂ}
    (he : ∀ y : Domain d, y.2.2 = x.2.2 → F =ᶠ[𝓝 y] fun _ ↦ a) : next F x = 0 := by
  have hh : (fun s ↦ squareP F (s,x.2)) = 0 := funext fun _ ↦ squareP_local (he _ rfl)
  unfold next integrate
  rw [hh]
  simp [Pi.zero_def]

end Packet

end RobustWave
