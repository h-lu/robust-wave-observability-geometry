module

public import Solution.SmoothQuotient

/-! Transverse division preserves local polynomial derivative bounds and the support of each field. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Divide

open Layer Lorentz.Repair
open Packet (Thin grade_mono)
variable {d n m : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {Z : Track d (Vec d) W}
    {f g : Family ι (Vec d)} {J : Fiber (Site d)} {u v z : Site d}
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞


variable {ρ : Site d → ℝ} {x : Site d}

theorem Moderate.fixed (W : Weight R) {g : Site d → ℝ} (h : Sm g) :
    Moderate W (fun _ ↦ g) :=
  ⟨fun _ ↦ h,fun _ ↦ Jets.fixed _ (StarFront.Kernel.local_flat h _)⟩

theorem Moderate.mul (hf : Moderate W f) (hg : Moderate W g) : Moderate W (f*g) :=
  ⟨fun i ↦ (hf.reg i).mul (hg.reg i),fun Z ↦ (hf.jets Z).mul (hg.jets Z)⟩

theorem Moderate.divide (hf : Moderate W f) (hr : Thin R) (M : Method ρ x) :
    Moderate W (fun i ↦ M.apply (f i)) := by
  rcases M.rule with ⟨J,he⟩|⟨a,ha,he⟩
  · simp only [he]
    exact (((hf.pull J.back_reg).quotient hr J.fiber).pull J.send_reg)
  simp only [he]
  exact (Moderate.fixed W ha).mul hf

def Regular (ρ : Site d → ℝ) (z : Site d) :=
  ρ z = 0 → ∃ v : Site d, fderiv ℝ ρ z v ≠ 0

theorem Regular.near (h : Regular ρ z) (hs : Sm ρ) : ∀ᶠ y in 𝓝 z, Regular ρ y := by
  by_cases hz : ρ z = 0
  · obtain ⟨v,hv⟩ := h hz
    have hh := (δ_reg hs v).continuous.continuousAt.eventually_ne (show δ v ρ z ≠ 0 from hv)
    exact hh.mono fun _ hy _ ↦ ⟨v,hy⟩
  exact (hs.continuous.continuousAt.eventually_ne hz).mono fun _ hy he ↦ (hy he).elim

theorem Regular.method (h : Regular ρ z) (hs : Sm ρ) : Nonempty (Method ρ z) := by
  apply method_exists hs
  intro hz
  obtain ⟨v,hv⟩ := h hz
  exact ⟨(fderiv ℝ ρ z v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

theorem Regular.cancel (h : Regular ρ z) (hs : Sm ρ)
    {g : Site d → ℝ} (hg : Sm g) (he : ρ*g =ᶠ[𝓝 z] 0) : g z = 0 := by
  by_cases hz : ρ z = 0
  · obtain ⟨v,hv⟩ := h hz
    have hd : δ v (ρ*g) z = 0 := by simp [δ,he.fderiv_eq]
    rw [δ_mul hs hg,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,hz,zero_mul,zero_add] at hd
    exact (mul_eq_zero.mp hd).resolve_right hv
  exact (mul_eq_zero.mp he.eq_of_nhds).resolve_left hz

theorem Regular.support (h : Regular ρ z) (hs : Sm ρ)
    {g : Site d → ℝ} (hg : Sm g) (he : ρ*g =ᶠ[𝓝 z] 0) :
    g =ᶠ[𝓝 z] 0 :=
  ((h.near hs).and he.eventuallyEq_nhds).mono fun _ hh ↦ hh.1.cancel hs hg hh.2

end Rays.Divide

end RobustWave
