module

public import Solution.StationaryInvisible

/-! Theorem 1.1 with the frozen quantifiers for all ranks, bounds, and real masses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

universe u
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

theorem theorem_1_1 :
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ W : Set X, RelOpen B.D W →
    (∀ n : ℕ, 0 < n → (Static B b W ↔ WithMargin B b W n)) ∧
    (Static B b W ↔ DetectsSmooth B b W) ∧
    (Static B b W → ∃ W₀, Margin B.D W W₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → XEstimate B b (J b ×ˢ W₀) V (upperCost C M)) ∧
    (¬ Static B b W → ∀ Z ⊆ W, IsCompact Z → ∀ k : ℕ, Massive B b Z B.D k) :=
  Rays.stationary_construction.conclusion

end RobustWave
