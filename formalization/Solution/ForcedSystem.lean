module

public import Solution.ForcedGrowth
public import Solution.SquareBound

/-! Stability of the wave equations under errors in initial data and forcing at both regularity levels. -/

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


variable {μ : ℝ} {R : ℝ → ℝ}

def forcingBound (b μ a r : ℝ) :=
  (μ^2 * a + 2*r^2) * Real.exp (18*μ*b)

theorem forcingBound_of_le {e e' a a' r : ℝ}
    (h : e ≤ (e' + 2*r^2) * Real.exp (9*μ*(t- -b))) (ha : a ≤ e)
    (he : e' ≤ μ^2*a') (hp : 1 ≤ μ) (hz : 0 ≤ a') (ht : t ∈ J b) :
    a ≤ forcingBound b μ a' r := by
  have hμ := zero_lt_one.trans_le hp
  exact ha.trans (h.trans (mul_le_mul (add_le_add he le_rfl)
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left ht.2 hμ.le]))
      (Real.exp_pos _).le (by positivity)))

theorem WeakSystem.forced (h : WeakSystem hB b U Z F) (hM : 0 ≤ M)
    (hμ : μ^2 = 1+M) (hp : 1 ≤ μ) (hR : MemLp R 2 𝕞)
    (hF : ∀ᵐ r ∂𝕞, ‖F r‖ ≤ M * ‖U r‖ + R r) (ht : t ∈ J b) :
    ‖U t‖^2 + ‖Z t‖^2 ≤ forcingBound b μ (‖U (-b)‖^2 + ‖Z (-b)‖^2) (l2 𝕞 R) := by
  obtain ⟨D⟩ := modes_nonempty hB n
  have hc : ContinuousOn (fun r ↦ D.weakPower hM (U r) (Z r)) (J b) :=
    (continuousOn_const.mul (h.pos.norm.pow 2)).add
      (h.vel.inner ((D.a.diagonal (D.weakDiagonal hM)).continuous.comp_continuousOn h.vel))
  refine forcingBound_of_le (family_forced hp D.ge_one (D.weight_mem hM)
    (D.weak_modal h) hc hR (fun r _ ↦ D.weakPower_sum hM hμ _ _) ?_ ht)
    (D.weakPower_bound hM _ _).1.1 ?_ hp (by positivity) ht
  · filter_upwards [hF] with r hr
    exact forced_power hμ hr D.b (hμ.symm ▸ (D.weakPower_bound hM _ _).2)
  rw [hμ]
  exact (D.weakPower_bound hM _ _).1.2

structure EnergySystem (hB : Admissible B) (b : ℝ) (Y : ℝ → H₀ hB n)
    (P F : ℝ → Lp (Vec n) 2 B.vol) : Prop where
  pos : ContinuousOn Y (J b)
  vel : ContinuousOn P (J b)
  weak : WeakSystem hB b (H₀.value hB n ∘ Y) ((H₀.value hB n).adjoint ∘ P) F

theorem EnergySystem.forced (h : EnergySystem hB b Y P F) (hM : 0 ≤ M)
    (hμ : μ^2 = 1+M) (hp : 1 ≤ μ) (hR : MemLp R 2 𝕞)
    (hF : ∀ᵐ r ∂𝕞, ‖F r‖ ≤ M * ‖T (Y r)‖ + R r) (ht : t ∈ J b) :
    ‖Y t‖^2 + ‖P t‖^2 ≤ forcingBound b μ (‖Y (-b)‖^2 + ‖P (-b)‖^2) (l2 𝕞 R) := by
  obtain ⟨D⟩ := modes_nonempty hB n
  have hc : ContinuousOn (fun r ↦ energyPower M (Y r) (P r)) (J b) :=
    ((h.pos.norm.pow 2).add (continuousOn_const.mul (h.weak.pos.norm.pow 2))).add (h.vel.norm.pow 2)
  refine forcingBound_of_le (family_forced hp D.ge_one (a := fun _ ↦ 1)
    (fun _ ↦ ⟨zero_le_one,le_rfl⟩) (D.energy_modal h.weak) hc hR
    (fun r _ ↦ D.energyPower_sum hμ _ _) ?_ ht)
    (energyPower_bound hM _ _).1.1 ?_ hp (by positivity) ht
  · filter_upwards [hF] with r hr
    exact forced_power hμ hr D.b (hμ.symm ▸ (energyPower_bound hM (Y r) (P r)).2)
  rw [hμ]
  exact (energyPower_bound hM _ _).1.2

theorem EnergySystem.stable (h : EnergySystem hB b Y P F) (ht : t ∈ J b) :
    ‖Y t‖^2 + ‖P t‖^2 ≤ forcingBound b 1 (‖Y (-b)‖^2 + ‖P (-b)‖^2) (l2 𝕞 F) := by
  simpa only [l2_norm h.weak.source] using
    h.forced (M := 0) le_rfl (by norm_num : (1:ℝ)^2 = 1+0) le_rfl h.weak.source.norm
      (by simp) ht

end RobustWave
