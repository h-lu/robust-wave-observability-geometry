module

public import Solution.MovingInvisible
public import Solution.WitnessTimes
public import Solution.ConvexWall

/-! Theorem 2.4 and Theorem 13.1 with the frozen quantifiers, including the full thin-tube lower bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

universe u
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

theorem theorem_2_4 :
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ W G : Set (ℝ × X),
    RelOpen (volumeBase B b) W → RelOpen (wallBase B b) G →
    (∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2) →
    (∀ n : ℕ, 0 < n → (Moving B b W G ↔ MovingEnergy B b W G n)) ∧
    (G = ∅ → ∀ n : ℕ, 0 < n → (Moving B b W G ↔
      ∃ W₀, Margin (volumeBase B b) W W₀ ∧ AllBalls B b W₀ n)) ∧
    (Moving B b W G →
      ∃ W₀ G₀, Margin (volumeBase B b) W W₀ ∧ Margin (wallBase B b) G G₀ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → HasTraces B b V ∧ EEstimate B b W₀ G₀ V (upperCost C M) ∧
          (G = ∅ → XEstimate B b W₀ V (upperCost C M))) ∧
    (¬ Moving B b W G → ∀ Z ⊆ W, IsCompact Z → ∀ Z' ⊆ G, IsCompact Z' →
      ∃ σ : ℝ, 0 < σ ∧ ∃ V u, Invisible B (b + σ) (Z ∪ Z') V u) :=
  Rays.moving_construction.conclusion

theorem theorem_13_1 :
    (∀ W : Set (Vec 2), RelOpen disk.D W → IsPreconnected W →
      (beta disk W < ⊤ ↔ (W ∩ Metric.sphere 0 1).Nonempty ∧
        (0 : Vec 2) ∈ interior (convexHull ℝ W))) ∧
    (∃ C a₀ : ℝ, 0 < C ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧ ∀ a ∈ Ioo 0 a₀,
      WithinTime a C (sSup ((fun W ↦ fullTime (beta disk W)) '' windows a)) ∧
      ∀ n : ℕ, 0 < n →
        WithinTime a C (sSup ((fun W ↦ timeAll disk W n) '' windows a)) ∧
        ∀ e : Vec 2, ‖e‖ = 1 → ∀ r ∈ Ioc 0 a,
          ENNReal.ofReal (Real.pi / a - C) ≤ timeAll disk (tube a r e) n) := by
  apply DiskUpper.conclusion
  apply DiskUpper.of_witness_solutions
  exact fun _ hb _ hf ↦ Or.inl (Rays.realizes disk_admissible disk_weakWall hb hf)

end RobustWave
