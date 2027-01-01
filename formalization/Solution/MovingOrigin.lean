module

public import Solution.TraceAcceleration

/-! Quadratic comparison centered at a moving signed travel parameter. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Vertical

open Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
open Layer
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E × ℝ → ℝ} {s : ℝ}


def shift (f : E × ℝ → ℝ) (b : (E × ℝ) × ℝ) := f (b.1.1,b.1.2+b.2)

theorem shift_reg (hf : Sm f) : Sm (shift f) :=
  hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.add contDiff_snd))

theorem shift_deriv (hf : Sm f) :
    δ (0,1) (shift f) = shift (δ (0,1) f) := by
  ext ⟨⟨y,s⟩,t⟩
  have h := (last_deriv hf y (s+t)).comp t ((hasDerivAt_id' t).const_add s)
  rw [mul_one] at h
  exact (last_deriv (shift_reg hf) (y,s) t).unique h

theorem moving (hf : Sm f) (h : δ (0,1) (δ (0,1) f) (x,0) < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 ((x,(0:ℝ)),(0:ℝ)),
      f (b.1.1,b.1.2+b.2) ≤ f b.1 + b.2 * δ (0,1) f b.1 - c*b.2^2 := by
  have hh : δ (0,1) (δ (0,1) (shift f)) ((x,0),0) < 0 := by
    rw [shift_deriv hf,shift_deriv (δ_reg hf _)]
    simpa only [shift,add_zero] using h
  simpa only [shift_deriv hf,shift,add_zero,Prod.mk.eta] using quadratic (shift_reg hf) hh

end Rays.Vertical

end RobustWave
