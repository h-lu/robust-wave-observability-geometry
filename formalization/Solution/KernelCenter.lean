module

public import Solution.KernelPeak

/-! Recovery of arbitrary continuous Banach-valued data at the central time. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Transmute

open Aperture Real StarFront.Kernel
local notation "Sm" => ContDiff ℝ ∞
local notation "E" => Plane
local notation "θ" => ((1,0):E)
local notation "ξ" => ((0,axis 0):E)
variable {T M N t s a b : ℝ} {z : E} {f g : E → ℂ} {m k : ℕ} {v : Bool}
variable {ρ : Window}


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {u : ℝ → V}

theorem Room.center (h : Room M T) (hρ : ρ.rOut ≤ M) (v : Bool) (hu : Continuous u) :
    Tendsto (fun N ↦ gain ρ v T N • ∫ s, weight ρ v T N s • u s) atTop (𝓝 (u 0)) := by
  have hm := zero_lt_one.trans_le h.size
  have he (N : ℝ) :
      gain ρ v T N • (∫ s, weight ρ v T N s • u s) =
      ∫ s in J M, peak ρ v T N s • u s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun s hs ↦ by rw [peak_off hρ v T N hs,zero_smul]),←integral_smul]
    simp_rw [peak,mul_smul]
  simp_rw [he]
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (x₀ := (0:ℝ)) measurableSet_Icc (t:=J M) measurableSet_Icc (Subset.refl _)
    self_mem_nhdsWithin (by simp [J]) ?_ (fun U hU hx ↦ h.vanishes hρ v (hU.mem_nhds hx))
    ?_ ?_ (hu.continuousOn.integrableOn_compact isCompact_Icc)
    (hu.continuousAt.continuousWithinAt)
  · filter_upwards [large ρ] with N hn s _
    exact mul_nonneg (h.gain_bounds hρ v hn.1 hn.2).1.le (h.nonneg hρ _ hn.1 _)
  · apply tendsto_const_nhds.congr'
    filter_upwards [large ρ] with N hn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦ peak_off hρ v T N hs)]
    unfold peak
    rw [integral_const_mul,(h.gain_bounds hρ v hn.1 hn.2).2.2]
  exact .of_forall fun N ↦
    ((weight_integrable h.pos ρ v N).const_mul (gain ρ v T N)).integrableOn.aestronglyMeasurable

end Transmute

end RobustWave
