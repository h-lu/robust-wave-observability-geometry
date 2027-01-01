module

public import Solution.WitnessConsequences

/-! The full statements follow once the corresponding construction on witnesses has been proved. These implications leave the two geometric PDE hypotheses explicit. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

universe u
local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)

def StationaryConstruction : Prop :=
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ F, Stays B b F → Localizes B b F

def MovingConstruction : Prop :=
    ∀ {d : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
      [ChartedSpace (Vec d) X] [IsManifold (Iₑ d) ∞ X]
      (B : Body d X), Admissible B → WeakWall B →
    ∀ b : ℝ, 0 < b → ∀ F, Stays B b F → RealizesWitness B b F

theorem StationaryConstruction.conclusion (h : StationaryConstruction.{u}) :
    Goal.theorem_1_1.{u} := by
  intro d X _ _ _ _ _ _ _ B hB hw b hb O ho
  have hL := h B hB hw b hb
  have hD := static_of_localizes hB hb ho hL
  exact ⟨fun n hn ↦ ⟨fun hs ↦ hs.withMargin hB hb ho hn,
    fun hm ↦ hD (hm.detectsSmooth hB hb hn)⟩,
    ⟨fun hs ↦ hs.detectsSmooth hB hb ho,hD⟩,
    fun hs ↦ hs.upper hB hb ho,static_localizes hB ho hL⟩

theorem MovingConstruction.conclusion (h : MovingConstruction.{u}) :
    Goal.theorem_2_4.{u} := by
  intro d X _ _ _ _ _ _ _ B hB hw b hb W G hW hG ha
  have hr := h B hB hw b hb
  exact ⟨fun n hn ↦ ⟨fun hm ↦ hm.energy hB hb hW hG hn,
    fun he ↦ moving_of_realizes hB hb hW hG ha hr hn (Or.inl he)⟩,
    fun hg n hn ↦ ⟨fun hm ↦ hm.displacement hB hb hW hG hg hn,
    fun he ↦ moving_of_realizes hB hb hW hG ha hr hn (Or.inr ⟨hg,he⟩)⟩,
    fun hm ↦ hm.upper hB hb hW hG,moving_realizes hB hW hG ha hr⟩

end RobustWave
