module

public import Solution.EnergyLimit
public import Solution.FullObservation

/-! Quantitative propagation to the middle slab for the two regularities in the statement. Only the energy estimate uses wall data. -/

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

theorem weak_reach (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (h : Moving B b W₀ ∅) :
    ∃ r ∈ Ioo 0 b, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → ∀ M : ℝ, 0 ≤ M →
      M^2 ≤ t^3 → ∀ n : ℕ, ∀ A : Potential X n, InBall B b M A →
      ∀ w v, Weak B b A w v →
        l2 ((μ).restrict (Icc 0 r ×ˢ B.D)) w ^ 2 ≤
          Real.exp (K*t)*l2 ((μ).restrict W₀) w^2 + Real.exp (-t)*l2 μ w^2 := by
  have hg : RelOpen (wallBase B b) ∅ := by
    exact ⟨∅,isOpen_empty,by simp⟩
  obtain ⟨r,hr,K,hK,hh⟩ := smooth_reach (en := false) hB hb hw hg h (fun _ ↦ rfl)
  refine ⟨r,hr,K,hK,fun t ht M hM hmt n A hV w v h' ↦ ?_⟩
  obtain ⟨f,hf,hc⟩ := limit_weak hB hV hM h'
  have hU := hf univ
  rw [Measure.restrict_univ] at hU
  exact le_of_tendsto_of_tendsto' (hf _) (((hc W₀).const_mul _).add (hU.const_mul _))
    (fun j ↦ hh _ ht _ hM hmt n (f j))

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem readout_sq (B : Body d X) (b : ℝ) (W₀ G₀ : Set (ℝ × X))
    (w q : ℝ × X → Vec n) (g : ℝ × X → ℝ) (k : ℝ × X → Vec n) :
    eMass B b w q g W₀ + l2 ((slab B.area b).restrict G₀) k^2 ≤
      energyReadout B b W₀ G₀ w q g k ^ 2 := by
  have hp : 0 ≤ eMass B b w q g W₀ := by unfold eMass; dsimp; positivity
  change _ ≤ (Real.sqrt (eMass B b w q g W₀) + l2 ((slab B.area b).restrict G₀) k)^2
  rw [add_sq,Real.sq_sqrt hp]
  exact add_le_add_left (le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (l2_nonneg _ _))) _

theorem energy_reach (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (J b ×ˢ B.D) W₀) (hg : RelOpen (wallBase B b) G₀)
    (h : Moving B b W₀ G₀) :
    ∃ r ∈ Ioo 0 b, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t → ∀ M : ℝ, 0 ≤ M →
      M^2 ≤ t^3 → ∀ n : ℕ, ∀ A : Potential X n, InBall B b M A →
      ∀ w q g k, Energy B b A w q g → NormalTrace B b A w q k →
        eMass B b w q g (Icc 0 r ×ˢ B.D) ≤
          Real.exp (K*t)*energyReadout B b W₀ G₀ w q g k ^ 2 +
            Real.exp (-t)*eMass B b w q g univ := by
  obtain ⟨r,hr,K,hK,hh⟩ := smooth_reach (en := true) hB hb hw hg h (by simp)
  refine ⟨r,hr,K,hK,fun t ht M hM hmt n A hV w q g k h' hk ↦ ?_⟩
  obtain ⟨f,hf,hc⟩ := limit_energy hB hb hV hM h' hk
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
    (readout_sq B b W₀ G₀ w q g k) (Real.exp_pos _).le) le_rfl)
  exact le_of_tendsto_of_tendsto' (hf _) (((hc _ _).const_mul _).add ((hf _).const_mul _))
    (fun j ↦ hh _ ht _ hM hmt n (f j))

end Lorentz

end RobustWave
