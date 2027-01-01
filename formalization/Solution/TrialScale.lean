module

public import Solution.SignedBand

/-! The loss from correcting a residual is subexponential on the two-thirds scale. -/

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
variable {Y' : ℝ → H₀ hB n} {P' F' R : ℝ → Lp (Vec n) 2 B.vol}
    {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

open Real

theorem eventually_small_exp {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, D*exp (9*Real.sqrt (1+x)*b)*x ≤ exp (c*x^(2/3:ℝ)) := by
  have h₁ := tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)
  have h₂ := tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁.eventually
    (eventually_ge_atTop (18*|b|/(c/2))), h₂.eventually
    (Propagation.poly_exp |D| (half_pos hc) 2)] with x hx hD he
  have hx' : 0 < x := by linarith
  have ha : Real.sqrt (1+x) ≤ 2*x^(1/2:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,← Real.sqrt_eq_rpow, Real.sq_sqrt hx'.le]
    exact ⟨by positivity,by linarith⟩
  have hb' : 9*Real.sqrt (1+x)*b ≤ c/2*x^(2/3:ℝ) := by
    have hu : 18*|b| ≤ c/2*x^(1/6:ℝ) :=
      (div_le_iff₀' (half_pos hc)).mp hD
    rw [show (2/3:ℝ) = 1/6+1/2 by norm_num,rpow_add hx',← mul_assoc]
    have hg := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ x^(1/2:ℝ) by positivity)
    refine (mul_le_mul_of_nonneg_left (le_abs_self b) (show 0 ≤ 9*Real.sqrt (1+x) by positivity)).trans ?_
    linarith only [hg,mul_le_mul_of_nonneg_right ha (abs_nonneg b)]
  have hg : x ≤ (x^(2/3:ℝ))^2 := by
    rw [← rpow_mul_natCast hx'.le]
    simpa using rpow_le_rpow_of_exponent_le hx (show (1:ℝ) ≤ 2/3*(2:ℕ) by norm_num)
  have hle : D*x ≤ exp (c/2*x^(2/3:ℝ)) :=
    (mul_le_mul (le_abs_self _) hg hx'.le (abs_nonneg _)).trans he
  rw [mul_right_comm,show c*x^(2/3:ℝ) = c/2*x^(2/3:ℝ)+c/2*x^(2/3:ℝ) by ring,exp_add]
  exact mul_le_mul hle (exp_le_exp.mpr hb') (exp_pos _).le (exp_pos _).le

set_option synthInstance.maxHeartbeats 100000 in
theorem trial_scale_small (hB : Admissible B) (hb : 0 < b) (n : ℕ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ M : ℝ in atTop, 2*trialScale hB b M n ≤ exp (c*M^(2/3:ℝ)) := by
  let k := ‖normalOp hB b n‖
  let D := 2*(6*rootDuration b + k*(2*rootDuration b+1))
  filter_upwards [eventually_small_exp (b := b) hc D,eventually_ge_atTop (1:ℝ)] with M he hM
  let R := exp (9*Real.sqrt (1+M)*b)
  have hr : 1 ≤ R := one_le_exp (by positivity)
  have hk : 0 ≤ k := norm_nonneg (normalOp hB b n)
  have h₁ := mul_le_mul_of_nonneg_right hM (mul_nonneg (show 0 ≤ R by linarith) (rootDuration_nonneg b))
  have h₂ := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr hM) hk
  refine le_trans ?_ he
  unfold trialScale wallScale errScale
  change 2*(3*(2*R)*rootDuration b + k*(M*(2*R)*rootDuration b+1)) ≤ D*R*M
  unfold D
  linarith only [h₁,h₂]

end RobustWave
