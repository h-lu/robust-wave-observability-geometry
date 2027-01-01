module

public import Solution.ResidualLimit

/-! Transfer of a strict lower-bound test to entire multipliers. One potential yields lower bounds for both prices and for both log suprema. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

open Real
namespace Traj

variable {Ω : Set (Vec d)} {hΩ : SmoothDomain Ω} {W G : Set (ℝ × Vec d)}
    {f : Traj hΩ.admissible 1} {a c : ℝ}

theorem periodic_prices (hf : f.OffWindow b W) (G : Set (ℝ × Vec d))
    (hp : 0 < P) (hb : 0 < b) (hM : 0 < M) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hσ : σ = 1 ∨ σ = -1) (hper : ∀ x, Function.Periodic (fun t ↦ V (t,x)) P)
    (hv : V ∈ band (flat Ω) b θ σ M)
    (ha : exp a * (trialScale hΩ.admissible b M 1 *
        l2 (slab (flat Ω).vol b) (residual (flat Ω) (scalar V) f.field)) <
      l2 (flat Ω).vol (fun x ↦ f.field (-b,x))) :
    ∃ U ∈ band (flat Ω) b θ σ M, EntirePeriodic P U ∧
      (a : EReal) ≤ ENNReal.log (price (XEstimate (flat Ω) b W (scalar U))) ∧
      (a : EReal) ≤ ENNReal.log (price (EEstimate (flat Ω) b W G (scalar U))) := by
  obtain ⟨U,hU,hu⟩ := EntirePeriodic.band_limit hΩ hp hM hθ.2 hσ hper hv
  have hh j := band_inBall hθ.1.le hM.le hσ (hU j).1
  have ht := ((f.residual_limit (band_inBall hθ.1.le hM.le hσ hv) hh hu).const_mul
    (trialScale hΩ.admissible b M 1)).const_mul (exp a)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  exact ⟨U j,(hU j).1,(hU j).2,hf.price G (hh j) hb hM.le hj⟩

end Traj

theorem cost_lower_of_periodic {Ω : Set (Vec d)}
    {cost : (ℝ × Vec d → ℝ) → ℝ≥0∞} {c : ℝ}
    (hc : 0 < c) (h : ∀ᶠ M : ℝ in atTop,
      ∃ U ∈ band (flat Ω) b θ σ M, EntirePeriodic P U ∧
        ((c*M^(2/3:ℝ) : ℝ) : EReal) ≤ ENNReal.log (cost U)) :
    CostLower Ω b θ σ P cost := by
  obtain ⟨M₀,h₀⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨c,M₀,hc,(h₀ _ le_rfl).2,fun M hM ↦ ?_⟩
  obtain ⟨U,hU,hu,hh⟩ := (h₀ _ hM).1
  exact ⟨le_logWorst hU hh,le_logWorst (V := U) ⟨hU,hu⟩ hh⟩

end RobustWave
