module

public import Solution.CutBound

/-! Localization at the variational resolvent. The bound on the limiting energy form depends on the value norm of the smooth test only. -/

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

variable {a g r : X → ℝ} {U : X → Vec n}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable [T2Space X] [BorelSpace X] [SecondCountableTopology X]

variable {hB : Admissible B}
open Core


theorem Core.cut_limit_bound (hB : Admissible B)
    (F : Lp (Vec n) 2 B.vol) {U : ℕ → Core hB n}
    (hU : Tendsto (fun j ↦ embed hB n (U j)) atTop (𝓝 ((H₀.value hB n).adjoint F)))
    (ha : ContMDiff (Iₑ d) Iᵣ ∞ a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (i : Fin n) (r : X → ℝ), ContMDiff (Iₑ d) Iᵣ ∞ r →
      (∀ x ∈ frontier B.D, r x = 0) → ∀ z : ℝ,
      Tendsto (fun j ↦ ∫ x, gradDot B r (a*compReal i (U j).rep) x ∂B.vol)
        atTop (𝓝 z) → |z| ≤ D * l2 B.vol r := by
  obtain ⟨C,hC,h₁,h₂⟩ := cut_constants hB ha
  let w := (H₀.value hB n).adjoint F
  refine ⟨‖F‖ * C + C * (2 * ‖w‖),by positivity,?_⟩
  intro i r hr hz z h
  let t := axisTest hB i (ha.mul hr) (fun x hx ↦ by simp [hz x hx])
  have hr' := hB.volumeFacts.memLp hr.continuous.continuousOn 2
  have ht : ‖valL hB n t‖ ≤ C * l2 B.vol r := by
    unfold t
    rw [axis_norm]
    refine l2_dominated (ha.mul hr).continuous.aestronglyMeasurable hr' hC.le ?_
    filter_upwards [hB.volumeFacts.ae_mem] with x hx
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h₁ x hx) (norm_nonneg _)
  have hu' : Tendsto (fun j ↦ ‖U j‖) atTop (𝓝 ‖w‖) := by
    simpa only [LinearIsometry.norm_map] using hU.norm
  have hi : Tendsto (fun j ↦ ⟪U j,t⟫) atTop (𝓝 ⟪F,valL hB n t⟫) := by
    have hi' := hU.inner (𝕜 := ℝ) (tendsto_const_nhds (x := embed hB n t))
    simpa only [LinearIsometry.inner_map_map,ContinuousLinearMap.adjoint_inner_left,
      H₀.value_embed] using hi'
  have hh : |⟪F,valL hB n t⟫ - z| ≤ l2 B.vol r * (C * (2 * ‖w‖)) := by
    refine le_of_tendsto_of_tendsto (hi.sub h).abs
      (hu'.const_mul 2 |>.const_mul C |>.const_mul (l2 B.vol r)) (.of_forall fun j ↦ ?_)
    dsimp only
    have he := (U j).cut_formula i ha hr hz
    have h₃ : ⟪U j,t⟫ - (∫ x, gradDot B r (a*compReal i (U j).rep) x ∂B.vol) =
        ∫ x, r x * cutError B a (compReal i (U j).rep) x ∂B.vol :=
      sub_eq_iff_eq_add'.mpr he.symm
    rw [h₃,norm_eq]
    have h₄ := cutError_cont hB ha (compReal_smooth i (U j).test.1)
    exact (abs_integral_mul_le_l2 hr' (hB.volumeFacts.memLp h₄.continuousOn 2)).trans
      (mul_le_mul_of_nonneg_left (h₂ i (U j).test) (l2_nonneg _ _))
  have h₅ := (abs_real_inner_le_norm F (valL hB n t)).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  calc
    _ = |⟪F,valL hB n t⟫ - (⟪F,valL hB n t⟫ - z)| := by rw [sub_sub_cancel]
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add h₅ hh).trans_eq (by ring))

end RobustWave
