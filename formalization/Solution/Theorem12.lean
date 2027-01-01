module

public import Solution.ExteriorSharp
public import Solution.TimeLimit

/-! Theorem 1.2, with the exact strict and non-strict endpoints and all mass and size quantifiers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

theorem theorem_1_2 :
    ∀ {d : ℕ} (Ω K : Set (Vec d)), SmoothDomain Ω → IsCompact K → K ⊆ Ω →
    Convex ℝ K → (interior K).Nonempty → ∀ b : ℝ, 0 < b →
    let B := flat Ω
    let W := B.D \ K
    let L := Metric.diam K
    let R := radius K
    let T := fullTime b
    let Tᵣ := fullTime R
    (∀ n : ℕ, 0 < n →
      (Free B b (Ω \ K) n ↔ L < T) ∧
      (AllBalls B b (J b ×ˢ (Ω \ K)) n ↔ L < T ∧ Tᵣ ≤ T) ∧
      (WithMargin B b W n ↔ Tᵣ < T)) ∧
    (T < Tᵣ → ∃ A ⊆ interior K, IsCompact A ∧
      ∀ k : ℕ, Massive B b (B.D \ interior K) A k) ∧
    (T = Tᵣ →
      (∀ W₀, Margin B.D W W₀ → ∀ k : ℕ, Massive B b (closure W₀) B.D k) ∧
      (L < Tᵣ → ∀ n : ℕ, 0 < n →
        (∀ M : ℝ, 0 ≤ M → ∃ b' ∈ Ioo 0 b, OneBall B b' (J b' ×ˢ (Ω \ K)) n M) ∧
        MonotoneOn (timeOne B (Ω \ K) n) (Ici 0) ∧
        Tendsto (timeOne B (Ω \ K) n) atTop (𝓝 (ENNReal.ofReal Tᵣ)))) := by
  intro d Ω K hΩ hK hk hc hi b hb
  dsimp only
  have hne := hi.mono interior_subset
  refine ⟨?_,Endpoint.inside hΩ hK hk hc hi hb,?_⟩
  · intro n hn
    exact ⟨Aperture.free_iff hΩ hK hk hc hi hb hn,
      ⟨fun h ↦ ⟨Endpoint.necessary_diam hΩ hK hk hc hi hb hn h,
        Endpoint.necessary_radius hΩ hK hk hc hi hb hn h⟩,
        fun h ↦ Endpoint.robust hΩ hK hk hne hb h.1 h.2 n⟩,
      Endpoint.margin_iff hΩ hK hk hc hi hb hn⟩
  · intro he
    refine ⟨fun _ hw k ↦ Endpoint.margin_waves hΩ hK hk hc hi hb he.le hw k,?_⟩
    intro hl n hn
    have := hΩ.volumeFacts.finite
    refine ⟨fun _ hM ↦ Endpoint.shorter_each hΩ hK hk hne hb hl he n hM,
      (timeOne_mono _ _ _).monotoneOn _,?_⟩
    rw [←Endpoint.limit_time hΩ hK hk hc hi hb hl he hn]
    exact timeOne_tendsto _ _ _

end RobustWave
