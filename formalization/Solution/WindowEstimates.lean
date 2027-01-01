module

public import Solution.GlobalError
public import Solution.PayCost

/-! Uniform two-thirds observability costs for the specified windows. The potential bound is taken after both windows and the constant. -/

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

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

local notation "μ" => slab B.vol b
local notation "ν" => slab B.area b
open Traj
namespace Lorentz
variable {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

theorem displacement_cost (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (h : Moving B b W₀ ∅) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, ∀ A : Potential X n,
      InBall B b M A → XEstimate B b W₀ A (upperCost C M) := by
  obtain ⟨r,hr,K,hK,hh⟩ := weak_reach hB hb hw h
  have ha : -b ∈ J b := ⟨le_rfl,by linarith⟩
  have hr' : r ∈ J b := ⟨by linarith [hr.1],hr.2.le⟩
  obtain ⟨C,hC,hu⟩ := hB.full_estimates (show 0 ∈ J b from ⟨by linarith,hb.le⟩) hr' hr.1
  obtain ⟨D,hD,hd⟩ := pay_cost (show 0 ≤ volume.real (J b) from measureReal_nonneg) hC hK
  refine ⟨D,hD,fun M hM n A hV w v hw ↦ ?_⟩
  obtain ⟨t,ht,hmt,ht'⟩ := hd M hM
  have hl := (hu M hM n A hV).1 w v hw
  exact (hl _ ha).trans (ht' _ _ _ (l2_nonneg _ _) (l2_nonneg _ _)
    (hh t ht M hM hmt n A hV w v hw) (weak_error hB hb hw hl))

theorem energy_cost (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (hg : RelOpen (wallBase B b) G₀)
    (h : Moving B b W₀ G₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, ∀ A : Potential X n,
      InBall B b M A → EEstimate B b W₀ G₀ A (upperCost C M) := by
  obtain ⟨r,hr,K,hK,hh⟩ := energy_reach hB hb hw hg h
  have ha : -b ∈ J b := ⟨le_rfl,by linarith⟩
  have hr' : r ∈ J b := ⟨by linarith [hr.1],hr.2.le⟩
  obtain ⟨C,hC,hu⟩ := hB.full_estimates (show 0 ∈ J b from ⟨by linarith,hb.le⟩) hr' hr.1
  obtain ⟨D,hD,hd⟩ := pay_cost (show 0 ≤ volume.real (J b) from measureReal_nonneg) hC hK
  refine ⟨D,hD,fun M hM n A hV w q g k hw hk ↦ ?_⟩
  obtain ⟨t,ht,hmt,ht'⟩ := hd M hM
  have hl := (hu M hM n A hV).2 w q g hw
  refine (hl _ ha).trans (ht' _ _ _ (Real.sqrt_nonneg _)
    (energyReadout_nonneg _ _ _ _ _ _ _ _) ?_ (energy_error hB hb hw hl))
  rw [Real.sq_sqrt (by positivity)]
  exact hh t ht M hM hmt n A hV w q g k hw hk

end Lorentz

end RobustWave
