module

public import Solution.WholeSpace
public import Solution.CostAbsorption

/-! The fixed whole-space observation estimate (full) with both terminal times and all intermediate times. No trace existence is required in this local step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

local notation "Iₑ" n:max => 𝓘(ℝ, Vec n)
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec d) X]
    [MeasurableSpace X] {B : Body d X} {p x : X} {y : Vec d}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E} {f : Vec d → E}
variable [IsManifold (Iₑ d) ∞ X]

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B} {b s t M : ℝ} {w q : ℝ × X → Vec n}
    {A : Potential X n} {v : ℝ → (X → Vec n) → ℝ}
    {U P F : ℝ → Lp (Vec n) 2 B.vol} {Z Y : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core


theorem Admissible.full_estimates (hB : Admissible B)
    (hs : s ∈ J b) (ht : t ∈ J b) (hst : s < t) :
    let R := (slab B.vol b).restrict (Icc s t ×ˢ B.D)
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, ∀ A : Potential X n, InBall B b M A →
      (∀ w v, Weak B b A w v → ∀ r ∈ J b,
        xNorm B w v r ≤ upperCost C M * l2 R w) ∧
      (∀ w p q, Energy B b A w p q → ∀ r ∈ J b, eNorm B w p q r ≤ upperCost C M *
        Real.sqrt (l2 R w^2 + l2 R p^2 + l2 R q^2)) := by
  obtain ⟨W⟩ := timeWeight_nonempty hst
  obtain ⟨C,hC,ha⟩ := W.absorb (b := b) (by linarith [hs.1,hs.2])
  refine ⟨C,hC,fun M hM n V hV ↦ ?_⟩
  have hp : 0 < Real.sqrt (1+M) := by positivity
  have hμ := Real.sq_sqrt (show 0 ≤ 1+M by positivity)
  have hh := ha M _ hM hμ hp
  exact ⟨fun _ _ h _ hr ↦ (h.full hB hV hM hμ hp W hs ht hst.le hr).trans
      (mul_le_mul_of_nonneg_right hh (l2_nonneg _ _)),
    fun _ _ _ h _ hr ↦ (h.full hB hV hM hμ hp W hs ht hr).trans
      (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))⟩

end RobustWave
