module

public import Solution.PositiveTimes
public import Solution.InvisibleObstruction
public import Solution.RotatingWitness

/-! How the two realizations of a closed witness give all observation converses. The realizations are explicit hypotheses here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
universe u
variable {d n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {b : ℝ} {F W G : Set (ℝ × X)} {O Z : Set X}

def Stays (B : Body d X) (b : ℝ) (F : Set (ℝ × X)) : Prop :=
  Witness B b (J b ×ˢ B.D) (J b ×ˢ frontier B.D) F

def RealizesWitness (B : Body d X) (b : ℝ) (F : Set (ℝ × X)) : Prop :=
  ∀ A : Set (ℝ × X), IsCompact A → Disjoint F A →
    ∃ σ : ℝ, 0 < σ ∧ ∃ V u, Invisible B (b + σ) A V u

def Localizes (B : Body d X) (b : ℝ) (F : Set (ℝ × X)) : Prop :=
  ∀ Z : Set X, IsCompact Z → Disjoint (Prod.snd '' F) Z →
    ∀ k : ℕ, Massive B b Z B.D k

theorem Witness.stays {H E : Set (ℝ × X)} (hw : Witness B b H E F)
    (hi : H ⊆ J b ×ˢ B.D) (he : E ⊆ J b ×ˢ frontier B.D) : Stays B b F :=
  hw.mono (hw.hidden.trans hi) (inter_subset_right.trans he)

variable [IsManifold (Iₑ d) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]

omit [BorelSpace X] [SecondCountableTopology X] in
theorem static_localizes (hB : Admissible B) (ho : RelOpen B.D O)
    (h : ∀ F, Stays B b F → Localizes B b F) (hn : ¬ Static B b O) :
    ∀ Z ⊆ O, IsCompact Z → ∀ k : ℕ, Massive B b Z B.D k := by
  obtain ⟨F,hF⟩ := (static_failure_iff hB ho).mp hn
  intro Z hz hc
  apply h F (hF.stays (prod_mono Subset.rfl sdiff_subset)
    (prod_mono Subset.rfl inter_subset_right)) Z hc
  apply disjoint_left.mpr
  rintro _ ⟨z,hi,rfl⟩ hj
  exact (hF.hidden hi).2.2 (hz hj)

omit [BorelSpace X] [SecondCountableTopology X] in
theorem moving_realizes (hB : Admissible B) (hw : RelOpen (volumeBase B b) W)
    (hg : RelOpen (wallBase B b) G)
    (ha : ∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2)
    (h : ∀ F, Stays B b F → RealizesWitness B b F) (hn : ¬ Moving B b W G) :
    ∀ Z ⊆ W, IsCompact Z → ∀ Z' ⊆ G, IsCompact Z' →
      ∃ σ : ℝ, 0 < σ ∧ ∃ V u, Invisible B (b + σ) (Z ∪ Z') V u := by
  obtain ⟨F,hF,_,hd⟩ := (moving_failure_iff hB hw hg ha).mp hn
  intro Z hz hc Z' hz' hc'
  exact h F (hF.stays sdiff_subset (sdiff_subset.trans inter_subset_right)) _
    (hc.union hc') (hd.mono_right (union_subset_union hz hz'))

theorem static_of_localizes (hB : Admissible B) (hb : 0 < b) (ho : RelOpen B.D O)
    (h : ∀ F, Stays B b F → Localizes B b F) (hD : DetectsSmooth B b O) : Static B b O := by
  by_contra hn
  obtain ⟨Z,hz,hc,hu⟩ := hD.excludes_massive hB hb
  exact hu B.D 0 (static_localizes hB ho h hn Z hz hc 0)

theorem moving_of_realizes (hB : Admissible B) (hb : 0 < b) (hw : RelOpen (volumeBase B b) W)
    (hg : RelOpen (wallBase B b) G)
    (ha : ∀ z ∈ G, WallCurvature B z.2 true ∨ ExposedEuclidean B z.2)
    (h : ∀ F, Stays B b F → RealizesWitness B b F) (hn : 0 < n)
    (hE : MovingEnergy B b W G n ∨ G = ∅ ∧
      ∃ W₀, Margin (volumeBase B b) W W₀ ∧ AllBalls B b W₀ n) : Moving B b W G := by
  by_contra hm
  have ht := moving_realizes hB hw hg ha h hm
  rcases hE with he|⟨rfl,W₀,h₀,he⟩
  · obtain ⟨Z,hz,hc,Z',hz',hc',hu⟩ := he.excludes_invisible hB hb hn
    obtain ⟨σ,hσ,V,u,hi⟩ := ht Z hz hc Z' hz' hc'
    exact hu _ (le_add_of_nonneg_right hσ.le) V u hi
  obtain ⟨Z,hz,hc,hu⟩ := he.moving_excludes hB hb hn h₀
  obtain ⟨σ,hσ,V,u,hi⟩ := ht Z hz hc ∅ Subset.rfl isCompact_empty
  exact hu _ (le_add_of_nonneg_right hσ.le) V u hi

end RobustWave
