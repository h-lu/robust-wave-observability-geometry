module

public import Solution.CriticalFailure

/-! The zero-data forced part and the exact free remainder. The estimates for the response only use the fixed potential bound and the weak normalization. -/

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

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

namespace Run
open Traj
variable (R : Run hB b M n)

def allowance (b M : ℝ) := Real.sqrt (forcingBound b 1 0 (l2 (timeVol b) (fun _ ↦ M * shortFactor b M)))

def responseData : CauchyData hB b n := (0,0,R.wave.source.toLp R.F)

def y₁ := disp R.responseData
def p₁ := speed R.responseData
def dU := T ∘ R.y₁
def dZ := (T).adjoint ∘ R.p₁

theorem driven : EnergySystem hB b R.y₁ R.p₁ R.F := by
  have he := solve R.responseData
  exact ⟨he.pos,he.vel,he.weak.congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) R.wave.source.coeFn_toLp⟩

theorem freeSystem : EnergySystem hB b (R.Y-R.y₁) (R.P-R.p₁) 0 := by
  simpa using R.sys.sub R.driven

theorem y₁_initial : R.y₁ (-b) = 0 :=
  congrArg Prod.fst (evolve_initial R.start_time.2 R.responseData)

theorem p_initial : R.p₁ (-b) = 0 :=
  congrArg Prod.snd (evolve_initial R.start_time.2 R.responseData)

theorem driven_bounds (h : R.size (-b) = 1) (ht : t ∈ J b) :
    ‖R.y₁ t‖ ≤ allowance b M ∧ ‖R.p₁ t‖ ≤ allowance b M := by
  have he := R.driven.forced (M := 0) le_rfl (by norm_num : (1:ℝ)^2 = 1+0) le_rfl
    (memLp_time (continuous_const (y := M * shortFactor b M)) b) (by
      filter_upwards [R.bound,ae_restrict_mem measurableSet_Icc] with s hs hs'
      rw [zero_mul,zero_add]
      exact hs.trans (mul_le_mul_of_nonneg_left ((R.pos_le s).trans (R.unit_le h hs')) R.hM)) ht
  simp only [R.y₁_initial,R.p_initial,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero] at he
  exact ⟨Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans he),
    Real.le_sqrt_of_sq_le ((le_add_of_nonneg_left (sq_nonneg _)).trans he)⟩

theorem response_diff (hs : s ∈ J b) (ht : t ∈ J b) :
    R.dU t - R.dU s = ∫ r in s..t, R.p₁ r := by
  have hh := R.driven.vel
  have hi := (hh.mono (J_sub (J_start hs) hs)).intervalIntegrable (μ := volume)
  have hj := (hh.mono (J_sub hs ht)).intervalIntegrable (μ := volume)
  have e := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at e
  change past b R.p₁ s + _ = past b R.p₁ t at e
  rw [← R.driven.increment hs,← R.driven.increment ht] at e
  change T (R.y₁ t) - T (R.y₁ s) = _
  exact sub_eq_iff_eq_add.mpr (by rw [← sub_add_cancel (T (R.y₁ t)) (T (R.y₁ (-b))),← e]; abel)

theorem response_lip (h : R.size (-b) = 1) (hs : s ∈ J b) (ht : t ∈ J b) :
    dist (R.dU t) (R.dU s) ≤ allowance b M * dist t s := by
  rw [dist_eq_norm,R.response_diff hs ht,Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun _ hr ↦
    (R.driven_bounds h (J_sub hs ht (uIoc_subset_uIcc hr))).2

end Run

end Endpoint

end RobustWave
