module

public import Solution.RingCost

/-! Theorem 14.1. Both logarithmic cost lower bounds for a prescribed sign and positive period. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

theorem theorem_14_1 :
    ∀ {d : ℕ} (Ω : Set (Vec d)), SmoothDomain Ω →
    ∀ b θ σ P : ℝ, 0 < b → θ ∈ Ioo 0 1 → (σ = 1 ∨ σ = -1) → 0 < P →
    let B := flat Ω
    (∀ O ⊆ Ω, IsOpen O → (∃ x r, 0 < r ∧ Metric.ball x r ⊆ Ω \ closure O) →
      CostLower Ω b θ σ P (fun V ↦ price (XEstimate B b (J b ×ˢ O) (scalar V)))) ∧
    (∀ W G : Set (ℝ × Vec d), RelOpen (J b ×ˢ B.D) W → G ⊆ J b ×ˢ frontier B.D →
      NullMeasurableSet G (slab B.area b) →
      (∃ x r, 0 < r ∧ Metric.ball x r ⊆ Ω ∧ Disjoint W (J b ×ˢ Metric.ball x r)) →
      CostLower Ω b θ σ P (fun V ↦ price (EEstimate B b W G (scalar V)))) := by
  intro d Ω hΩ b θ σ P hb hθ hσ hp
  dsimp only
  constructor
  · rintro O ho hop ⟨x,r,hr,hs⟩
    have hw : RelOpen (J b ×ˢ (flat Ω).D) (J b ×ˢ O) := by
      refine ⟨univ ×ˢ O,isOpen_univ.prod hop,?_⟩
      ext z
      exact ⟨fun hz ↦ ⟨⟨hz.1,subset_closure (ho hz.2)⟩,mem_univ _,hz.2⟩,
        fun hz ↦ ⟨hz.1.1,hz.2.2⟩⟩
    have hd : Disjoint (J b ×ˢ O) (J b ×ˢ Metric.ball x r) :=
      disjoint_left.mpr fun _ hz hy ↦ (hs hy.2).2 (subset_closure hz.2)
    exact (Layers.missed_costs hΩ hp hb hθ hσ hr (fun _ hy ↦ (hs hy).1) hw hd ∅).1
  rintro W G hw _ _ ⟨x,r,hr,hs,hd⟩
  exact (Layers.missed_costs hΩ hp hb hθ hσ hr hs hw hd G).2

end RobustWave
