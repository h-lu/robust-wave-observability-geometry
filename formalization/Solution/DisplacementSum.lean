module

public import Solution.WeightedDisplacement
public import Solution.PositiveSum

/-! Summation in the two Hilbert bases, with the original H⁻¹ velocity and an L² forcing term. -/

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


theorem Modes.countable (D : Modes hB n) : Countable D.idx := by
  have := hB.volumeFacts.finite
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact D.b.orthonormal.countable_of_separableSpace

theorem WeakSystem.weighted (h : WeakSystem hB b U Z F) (D : Modes hB n)
    (W : TimeWeight s t) (hs : s ∈ J b) (ht : t ∈ J b) (hst : s ≤ t) :
    (∫ r in Icc s t, W.η r^2 * (‖U r‖^2 + ‖Z r‖^2)) ≤
      7*W.K * ∫ r in Icc s t, (‖U r‖^2 + ‖F r‖^2) := by
  have := D.countable
  have sub : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
  have hi := h.pos.mono sub
  have hj := h.vel.mono sub
  have hf := h.source.mono_measure
    (Measure.restrict_mono (μ := volume) sub le_rfl)
  have hx (i : D.idx) := (D.weak_modal h i).x_cont.mono sub
  have hz (i : D.idx) : ContinuousOn (fun r ↦ ⟪D.a i,Z r⟫) (J b) :=
    continuousOn_const.inner h.vel
  have hl : HasSum (fun i ↦ ∫ r in Icc s t, W.η r^2 * (⟪D.b i,U r⟫^2 + ⟪D.a i,Z r⟫^2))
      (∫ r in Icc s t, W.η r^2 * (‖U r‖^2 + ‖Z r‖^2)) := by
    refine integrate_nonneg_series (fun i ↦ ?_) (fun i r ↦ by positivity)
      (fun r ↦ ((parseval_power D.b (U r)).add
        (parseval_power D.a (Z r))).mul_left _) ?_
    · exact ((W.smooth.continuous.pow 2).continuousOn.mul
        (((hx i).pow 2).add (((hz i).mono sub).pow 2))).aestronglyMeasurable measurableSet_Icc
    exact ((W.smooth.continuous.pow 2).continuousOn.mul
      ((hi.norm.pow 2).add (hj.norm.pow 2))).integrableOn_Icc
  have hr : HasSum (fun i ↦ ∫ r in Icc s t, (⟪D.b i,U r⟫^2 + ⟪D.b i,F r⟫^2))
      (∫ r in Icc s t, (‖U r‖^2 + ‖F r‖^2)) := by
    refine integrate_nonneg_series (fun i ↦ ?_) (fun i r ↦ by positivity)
      (fun r ↦ (parseval_power D.b (U r)).add (parseval_power D.b (F r))) ?_
    · exact (((hx i).pow 2).aestronglyMeasurable measurableSet_Icc).add
        (hf.const_inner (D.b i)).integrable_sq.aestronglyMeasurable
    exact Integrable.add (hi.norm.pow 2).integrableOn_Icc hf.norm.integrable_sq
  refine hasSum_le (fun i ↦ (D.weak_modal h i).integral_weighted
    (D.ge_one i) W hs ht hst (hz i) ?_) hl (hr.mul_left _)
  intro r
  rw [D.U_pair,mul_pow,D.freq_sq]

theorem WavePath.weighted (h : WavePath hB b A w U Z F M)
    (W : TimeWeight s t) (hs : s ∈ J b) (ht : t ∈ J b) (hst : s ≤ t) :
    (∫ r in Icc s t, W.η r^2 * (‖U r‖^2 + ‖Z r‖^2)) ≤
      7*W.K * ((1+M^2) * ∫ r in Icc s t, ‖U r‖^2) := by
  obtain ⟨D⟩ := modes_nonempty hB n
  have sub : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
  have hp := W.pos
  refine (h.toWeakSystem.weighted D W hs ht hst).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hμ : (volume : Measure ℝ).restrict (Icc s t) ≤ 𝕞 := Measure.restrict_mono sub le_rfl
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
    (Integrable.const_mul ((h.pos.mono sub).norm.pow 2).integrableOn_Icc _) ?_
  filter_upwards [h.bound.filter_mono (ae_mono hμ)] with r hr
  rw [add_mul,one_mul,← mul_pow]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hr _)

end RobustWave
