module

public import Solution.ConeReach

/-! Small-time increments tested against the original smooth Dirichlet core. A uniform bound on the matrix action gives a Lipschitz estimate for each tested velocity. -/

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

section
variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {g : ℝ → E₁}

theorem middle_span (ht : 0 ≤ t) (hb : t ≤ b) : Icc 0 t ⊆ J b :=
  Icc_subset_Icc (neg_nonpos.mpr (ht.trans hb)) hb

theorem past_diff (ht : 0 ≤ t) (hb : t ≤ b) (hi : Integrable g 𝕞) :
    past b g t - past b g 0 = ∫ s in Icc 0 t, g s := by
  have h₀ := ht.trans hb
  have h₁ := neg_nonpos.mpr h₀
  have h₂ : IntervalIntegrable g volume (-b) 0 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h₁).mpr
      (IntegrableOn.mono_set hi (Icc_subset_Icc le_rfl h₀))
  have h₃ : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr (IntegrableOn.mono_set hi (middle_span ht hb))
  have e := intervalIntegral.integral_add_adjacent_intervals h₂ h₃
  rw [intervalIntegral.integral_of_le h₁,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (h₁.trans ht),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at e
  exact sub_eq_iff_eq_add'.mpr e.symm

theorem past_norm (ht : 0 ≤ t) (hb : t ≤ b) (hi : Integrable g 𝕞)
    (h : ∀ᵐ s ∂𝕞, ‖g s‖ ≤ D) :
    ‖past b g t - past b g 0‖ ≤ t * D := by
  have hs := Measure.restrict_mono (μ := volume) (middle_span ht hb) le_rfl
  rw [past_diff ht hb hi]
  refine le_trans (norm_integral_le_of_norm_le
    (show Integrable (fun _ ↦ D) (volume.restrict (Icc 0 t)) from
      integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (ae_mono hs h)) ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le ht,sub_zero,smul_eq_mul]

end

namespace Run
variable (R : Run hB b M n) (g : Core hB n)

theorem tested_speed (ht : t ∈ J b) :
    ⟪R.Z t,embed hB n g⟫ - ⟪R.Z (-b),embed hB n g⟫ =
      ⟪past b R.U t,g.lapL⟫ - ⟪past b R.F t,valL hB n g⟫ := by
  have he : past b R.U t = T ((T).adjoint (past b R.U t - past b R.F t) -
      (R.Z t - R.Z (-b))) := R.wave.second t ht
  have hh : ⟪past b R.U t,g.shifted⟫ = ⟪_,g.shifted⟫ :=
    congrArg (fun y ↦ ⟪y,g.shifted⟫) he
  rw [← H₀.inner_embed,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,
    inner_sub_left,inner_sub_left,shifted,inner_sub_right] at hh
  linarith

def speedCost (b M : ℝ) (g : Core hB n) :=
  shortFactor b M * ‖g.lapL‖ + M * shortFactor b M * ‖valL hB n g‖

omit [SecondCountableTopology X] in
theorem speed_pos (hM : 0 ≤ M) : 0 ≤ speedCost b M g := by
  have := shortFactor_nonneg b M
  unfold speedCost
  positivity

theorem speed_change (hr : R.size (-b) = 1) (ht : 0 ≤ t) (hb : t ≤ b) :
    |⟪R.Z t,embed hB n g⟫ - ⟪R.Z 0,embed hB n g⟫| ≤ t * speedCost b M g := by
  have h₀ : 0 ∈ J b := ⟨neg_nonpos.mpr R.hb.le,R.hb.le⟩
  have he : ⟪R.Z t,embed hB n g⟫ - ⟪R.Z 0,embed hB n g⟫ =
      ⟪past b R.U t-past b R.U 0,g.lapL⟫ -
        ⟪past b R.F t-past b R.F 0,valL hB n g⟫ := by
    rw [inner_sub_left,inner_sub_left]
    linarith [R.tested_speed g ⟨h₀.1.trans ht,hb⟩,R.tested_speed g h₀]
  have hU : ∀ᵐ s ∂𝕞, ‖R.U s‖ ≤ shortFactor b M :=
    (ae_restrict_mem (show MeasurableSet (J b) from measurableSet_Icc)).mono
      (fun s hs ↦ (R.pos_le s).trans (R.unit_le hr hs))
  have hF : ∀ᵐ s ∂𝕞, ‖R.F s‖ ≤ M * shortFactor b M := by
    filter_upwards [R.bound,hU] with s hs hs'
    exact hs.trans (mul_le_mul_of_nonneg_left hs' R.hM)
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hu := past_norm ht hb (R.wave.pos.integrableOn_compact isCompact_Icc) hU
  have hf := past_norm ht hb (R.wave.source.integrable (by norm_num)) hF
  rw [he,speedCost,mul_add,← mul_assoc,← mul_assoc]
  exact (abs_sub _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))))

end Run

end Endpoint

end RobustWave
