module

public import Solution.Attenuation

/-! A localized family gives both lower bounds for every sufficiently large real multiplier bound, even when the true cost is infinite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

variable {d : ℕ} {P b M θ σ : ℝ} {V U : ℝ × Vec d → ℝ} {K : Set (ℝ × Vec d)}

namespace Trial
open Real Metric
variable {Ω O : Set (Vec d)} {hΩ : SmoothDomain Ω} {W G : Set (ℝ × Vec d)}
    {η Λ c r : ℝ} {x : Vec d} {j : ℕ}

theorem cost_of_sequence (hΩ : SmoothDomain Ω)
    (hp : 0 < P) (hb : 0 < b) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hσ : σ = 1 ∨ σ = -1) (ho : O ⊆ Ω)
    (hw : RelOpen (J b ×ˢ (flat Ω).D) W) (hd : Disjoint W (J b ×ˢ O))
    (G : Set (ℝ × Vec d))
    (hη : 0 < η) (hfit : θ*(1+η) < 1-η)
    (hΛ : 0 < Λ) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop, ∃ f V, Attenuated hΩ b σ P η Λ c O j f V) :
    CostLower Ω b θ σ P (fun V ↦ price (XEstimate (flat Ω) b W (scalar V))) ∧
    CostLower Ω b θ σ P (fun V ↦ price (EEstimate (flat Ω) b W G (scalar V))) := by
  let A := (1+η)*Λ
  have hA : 0 < A := by unfold A; positivity
  have hL : θ*A < (1-η)*Λ := by
    unfold A
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hfit hΛ
  let c' := c/2*(1/(2*A^(2/3:ℝ)))
  have h' : 0 < c' := by unfold c'; positivity
  have hh : ∀ᶠ M : ℝ in atTop, ∃ U ∈ band (flat Ω) b θ σ M, EntirePeriodic P U ∧
      ((c'*M^(2/3:ℝ) : ℝ) : EReal) ≤ ENNReal.log (price (XEstimate (flat Ω) b W (scalar U))) ∧
      ((c'*M^(2/3:ℝ) : ℝ) : EReal) ≤ ENNReal.log (price (EEstimate (flat Ω) b W G (scalar U))) := by
    filter_upwards [calibration hA hL,(index_tendsto hA).eventually h,
      trial_scale_small hΩ.admissible hb 1 h',eventually_gt_atTop (0:ℝ)] with M hm hj hs hM
    obtain ⟨f,V,hf⟩ := hj
    refine hf.transfer hp hb hM hθ hσ hm.1 hm.2.1 ho hw hd G ?_ hs
    unfold c'
    linarith only [mul_le_mul_of_nonneg_left hm.2.2 hc.le]
  constructor
  · apply cost_lower_of_periodic h'
    filter_upwards [hh] with M hm
    obtain ⟨U,hU,hp,hx,_⟩ := hm
    exact ⟨U,hU,hp,hx⟩
  apply cost_lower_of_periodic h'
  filter_upwards [hh] with M hm
  obtain ⟨U,hU,hp,_,he⟩ := hm
  exact ⟨U,hU,hp,he⟩

end Trial

end RobustWave
