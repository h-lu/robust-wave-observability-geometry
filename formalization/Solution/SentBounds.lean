module

public import Solution.SpillEstimate

/-! All time derivatives on a fixed slab, uniformly for large real mass parameters. -/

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
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {u w : ℝ → V}


namespace Room
variable (h : Room M T)
include h
omit [CompleteSpace V]

theorem send_bound (hρ : ρ.rOut ≤ M) (v : Bool) (hu : Sm u) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ t, |t| ≤ M →
          ‖iteratedDeriv k (send ρ v T N u) t‖ ≤ C*N^(k+2) := by
  obtain ⟨C,hC,hc⟩ := h.control k
  let A := ∫ s, ‖crop ρ u s‖
  have hp := h.charge_pos
  have ha : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨1+(charge M T)⁻¹*C*A,by positivity,?_⟩
  filter_upwards [large ρ] with N hn t ht
  have hN := zero_le_one.trans hn.1
  have hg := h.gain_bounds hρ v hn.1 hn.2
  have hb := pour_le (t:=t) (f:=tick k (wave 0 0 T N)) v _ (crop_smooth ρ hu).continuous
    (crop_support ρ u) (P:=C * N^k) (fun s hs ↦ by
      have ht' := h.pos
      exact (hc N hn.1 t ht s (crop_mem hρ hs)).trans
        (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hN) (by positivity)))))
  rw [iter_send _ _ h.pos _ hu,norm_smul,Real.norm_of_nonneg hg.1.le]
  refine (mul_le_mul hg.2.1 hb (norm_nonneg _) (by positivity)).trans ?_
  change _ * (C * N^k * A) ≤ _
  rw [pow_add]
  nlinarith only [show 0 ≤ N^k*N^2 by positivity]

theorem spill_bound (hρ : ρ.rOut ≤ M) (v : Bool) (hu : Sm u) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ t, |t| ≤ M →
      ‖iteratedDeriv k (spill ρ v T N u) t‖ ≤ C*N^(k+3)*exp (-margin T ρ * N) := by
  obtain ⟨C,hC,hc⟩ := h.bound_integrals hρ v hu k
  have hp := h.charge_pos
  refine ⟨(charge M T)⁻¹*C,by positivity,?_⟩
  filter_upwards [large ρ] with N hn t ht
  have hg := h.gain_bounds hρ v hn.1 hn.2
  rw [iter_spill _ _ h.pos _ hu,norm_smul,Real.norm_of_nonneg hg.1.le]
  exact (mul_le_mul hg.2.1 (hc N hn.1 t ht) (norm_nonneg _) (hg.1.le.trans hg.2.1)).trans_eq
    (by ring)
end Room

end Transmute

end RobustWave
