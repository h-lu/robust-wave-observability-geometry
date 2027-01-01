module

public import Solution.BasisPower
public import Solution.FamilyGrowth

/-! Positive-order shifted energy, expressed using the variational norm of the position and the L² norm of its velocity. -/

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

variable {hB : Admissible B} {u v w : X → Vec n}

variable {M μ : ℝ}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "H" => H₀ hB n
local notation "T" => H₀.value hB n

def energyPower (M : ℝ) (Y : H) (P : L) :=
  ‖Y‖^2 + M*‖T Y‖^2 + ‖P‖^2

theorem Modes.energyPower_sum (D : Modes hB n) (hμ : μ^2 = 1+M) (Y : H) (P : L) :
    HasSum (fun i ↦ modeEnergy μ 1 (D.κ i) ⟪D.b i,T Y⟫ ⟪D.b i,P⟫)
      (energyPower M Y P) := by
  have h := ((parseval_power D.a Y).add ((parseval_power D.b (T Y)).mul_left M)).add
    (parseval_power D.b P)
  convert! h using 1
  funext i
  rw [modeEnergy,D.a_pair,mul_pow,D.freq_sq,hμ]
  ring

theorem energyPower_bound (hM : 0 ≤ M) (Y : H) (P : L) :
    energyPower M Y P ∈ Icc (‖Y‖^2 + ‖P‖^2) ((1+M)*(‖Y‖^2 + ‖P‖^2)) ∧
      (1+M)*‖T Y‖^2 ≤ energyPower M Y P := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (H₀.value_le Y) 2
  unfold energyPower
  exact ⟨⟨by linarith [mul_nonneg hM (sq_nonneg ‖T Y‖)],
    by linarith [mul_le_mul_of_nonneg_left h hM,mul_nonneg hM (sq_nonneg ‖P‖)]⟩,
    by linarith [sq_nonneg ‖P‖]⟩

end RobustWave
