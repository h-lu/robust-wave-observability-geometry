module

public import Solution.SquareBound
public import TauCeti.Analysis.Sobolev.Wkp.Classical

/-! Pointwise size of a classical two-jet. The Sobolev norm of a smooth representative bounds its L² norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open TauCeti TopologicalSpace
variable {d : ℕ}
local notation "V" => Vec d
variable {f : Vec d → ℝ} {y : Vec d}


def twoJetNorm (f : V → ℝ) (y : V) : ℝ :=
  ‖f y‖ + ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖

theorem twoJetNorm_nonneg (f : V → ℝ) (y : V) : 0 ≤ twoJetNorm f y := by
  unfold twoJetNorm
  positivity

theorem twoJetNorm_value (f : V → ℝ) (y : V) : ‖f y‖ ≤ twoJetNorm f y := by
  unfold twoJetNorm
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)))

theorem twoJetNorm_first (f : V → ℝ) (y : V) : ‖fderiv ℝ f y‖ ≤ twoJetNorm f y := by
  unfold twoJetNorm
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)))

theorem twoJetNorm_second (f : V → ℝ) (y : V) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ twoJetNorm f y :=
  le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem twoJetNorm_iter (f : V → ℝ) :
    twoJetNorm f = (fun y ↦ ‖iteratedFDeriv ℝ 0 f y‖) +
      (fun y ↦ ‖iteratedFDeriv ℝ 1 f y‖) + (fun y ↦ ‖iteratedFDeriv ℝ 2 f y‖) := by
  ext x
  simp only [Pi.add_apply,twoJetNorm,norm_iteratedFDeriv_zero,
    ← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one]

set_option maxHeartbeats 600000 in
theorem twoJetNorm_l2 {Ω : Opens V} {u : Wkp volume Ω 2 2} (hf : ContDiff ℝ ∞ f)
    (hu : Wkp.value 2 u =ᵐ[volume.restrict Ω] f) :
    MemLp (twoJetNorm f) 2 (volume.restrict Ω) ∧ l2 (volume.restrict Ω) (twoJetNorm f) ≤ 3 * ‖u‖ := by
  have hf₂ : ContDiffOn ℝ (↑(2:ℕ) : WithTop ℕ∞) f Ω :=
    (hf.of_le (by simp)).contDiffOn
  have hv := Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 u hf₂ hu
  have hh (i : ℕ) (hi : i ≤ 2) :
      l2 (volume.restrict Ω) (fun y ↦ ‖iteratedFDeriv ℝ i f y‖) ≤ ‖u‖ := by
    rw [l2_norm (hv i hi)]
    exact Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 u hf₂ hu _ hi
  rw [twoJetNorm_iter]
  have h0 := (hv 0 (by decide)).norm
  have h1 := (hv 1 (by decide)).norm
  have h2 := (hv 2 (by decide)).norm
  refine ⟨(h0.add h1).add h2, (l2_triangle (h0.add h1) h2).trans ?_⟩
  rw [show 3 * ‖u‖ = ‖u‖ + ‖u‖ + ‖u‖ by ring]
  exact add_le_add ((l2_triangle h0 h1).trans
    (add_le_add (hh 0 (by decide)) (hh 1 (by decide)))) (hh 2 (by decide))

end RobustWave
