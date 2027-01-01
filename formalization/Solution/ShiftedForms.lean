module

public import Solution.BasisPower
public import Solution.FamilyGrowth

/-! The two shifted forms in §3.1. The weak form is multiplied by μ² so both dominate μ² times the displacement norm squared. -/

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

namespace Modes
open Core
variable (D : Modes hB n)
local notation "L" => Lp (Vec n) 2 B.vol
local notation "H" => H₀ hB n
local notation "T" => H₀.value hB n


variable {M μ : ℝ}

def weakWeight (M : ℝ) (i : D.idx) := (1 + M) / (D.κ i + M)

theorem weight_mem (hM : 0 ≤ M) (i : D.idx) : D.weakWeight M i ∈ Icc (0:ℝ) 1 := by
  have hk := D.pos i
  exact ⟨div_nonneg (by positivity) (by positivity),div_le_one_of_le₀
    (add_le_add_left (D.ge_one i) M) (by positivity)⟩

theorem diag_mem (hM : 0 ≤ M) (i : D.idx) :
    D.weakWeight M i * D.κ i ∈ Icc (1:ℝ) (1+M) := by
  have hk := D.pos i
  have hp : 0 < D.κ i + M := by positivity
  unfold weakWeight
  rw [div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ hp).mpr (by nlinarith [mul_nonneg hM (sub_nonneg.mpr (D.ge_one i))]),
    (div_le_iff₀ hp).mpr (by nlinarith)⟩

def weakDiagonal (hM : 0 ≤ M) : lp (fun _ : D.idx ↦ ℝ) ⊤ :=
  ⟨fun i ↦ D.weakWeight M i * D.κ i,memℓp_infty (by
    refine ⟨1+M,?_⟩
    rintro _ ⟨i,rfl⟩
    have h := D.diag_mem hM i
    change ‖D.weakWeight M i * D.κ i‖ ≤ 1 + M
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h.1)]
    exact h.2)⟩

def weakPower (hM : 0 ≤ M) (u : L) (z : H) :=
  (1+M)*‖u‖^2 + ⟪z,D.a.diagonal (D.weakDiagonal hM) z⟫

theorem weakPower_sum (hM : 0 ≤ M) (hμ : μ^2 = 1+M) (u : L) (z : H) :
    HasSum (fun i ↦ modeEnergy μ (D.weakWeight M i) (D.κ i) ⟪D.b i,u⟫ ⟪D.U i,z⟫)
      (D.weakPower hM u z) := by
  have h := ((parseval_power D.b u).mul_left (1+M)).add
    (diagonal_power D.a (D.weakDiagonal hM) z)
  convert! h using 1
  funext i
  rw [modeEnergy,D.U_pair,mul_pow,D.freq_sq,hμ]
  change _ = (1 + M) * ⟪D.b i,u⟫ ^ 2 + D.weakWeight M i * D.κ i * ⟪D.a i,z⟫ ^ 2
  unfold weakWeight
  have hi := D.pos i
  have h₀ : 0 < D.κ i + M := by positivity
  field_simp
  ring

theorem weakPower_bound (hM : 0 ≤ M) (u : L) (z : H) :
    D.weakPower hM u z ∈ Icc (‖u‖^2 + ‖z‖^2) ((1+M)*(‖u‖^2 + ‖z‖^2)) ∧
      (1+M)*‖u‖^2 ≤ D.weakPower hM u z := by
  have h := diagonal_estimate D.a (D.weakDiagonal hM) (D.diag_mem hM) z
  unfold weakPower
  rw [mul_add]
  exact ⟨⟨add_le_add (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right hM)) h.1,
    add_le_add le_rfl h.2⟩,le_add_of_nonneg_right ((sq_nonneg _).trans h.1)⟩

end Modes

end RobustWave
