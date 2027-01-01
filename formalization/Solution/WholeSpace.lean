module

public import Solution.FullCost

/-! Equation (full) of Section 3 and the corresponding H¹ estimate for the whole space over any closed interval of positive length. -/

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


variable {μ r : ℝ}

theorem Weak.full (h : Weak B b A w v) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M) (hμ : μ^2 = 1 + M) (hp : 0 < μ)
    (W : TimeWeight s t) (hs : s ∈ J b) (ht : t ∈ J b) (hst : s ≤ t) (hr : r ∈ J b) :
    xNorm B w v r ≤ W.cost b μ M * l2 ((slab B.vol b).restrict (Icc s t ×ˢ B.D)) w := by
  obtain ⟨U,Z,F,hw,he⟩ := h.hilbert hB hV hM
  have sub : Icc s t ⊆ J b := Icc_subset_Icc hs.1 ht.2
  refine W.estimate (E := fun r ↦ ‖U r‖^2 + ‖Z r‖^2) hM hp
    ((W.smooth.continuous.pow 2).continuousOn.mul
      (((hw.pos.mono sub).norm.pow 2).add ((hw.vel.mono sub).norm.pow 2))).integrableOn_Icc
    (l2_nonneg _ _) (fun z hz ↦ ?_) ?_
  · have hz' := sub hz
    have hh := (h.growth hB hV hM hμ hp hz' hr).trans
      (mul_le_mul_of_nonneg_right (le_growthFactor hp hz' hr) (Real.sqrt_nonneg _))
    have hh' := pow_le_pow_left₀ (show 0 ≤ xNorm B w v r from Real.sqrt_nonneg _) hh 2
    rw [mul_pow,(he z hz').2,Real.sq_sqrt (by positivity)] at hh'
    exact hh'
  have hh : (∫ z in Icc s t, ‖U z‖^2) =
      l2 ((slab B.vol b).restrict (Icc s t ×ˢ B.D)) w ^ 2 := by
    rw [← (h.1.local_average hB.volumeFacts hs ht).2]
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun z hz ↦ congrArg (· ^ 2) (l2_norm_of_rep (hw.repr z (sub hz))).symm
  rw [← hh]
  exact hw.weighted W hs ht hst

theorem Energy.full {p : ℝ × X → Vec n} {g : ℝ × X → ℝ}
    (h : Energy B b A w p g) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M) (hμ : μ^2 = 1 + M) (hp : 0 < μ)
    (W : TimeWeight s t) (hs : s ∈ J b) (ht : t ∈ J b) (hr : r ∈ J b) :
    let ν := (slab B.vol b).restrict (Icc s t ×ˢ B.D)
    eNorm B w p g r ≤ W.cost b μ M * Real.sqrt (l2 ν w^2 + l2 ν p^2 + l2 ν g^2) := by
  obtain ⟨hi,he⟩ := energy_average h hB.volumeFacts hs ht
  have hj := IntegrableOn.continuousOn_mul
    (g := fun r ↦ W.η r^2) (W.smooth.continuous.pow 2).continuousOn hi isCompact_Icc
  refine W.estimate (E := fun r ↦ eNorm B w p g r^2) hM hp hj (Real.sqrt_nonneg _)
    (fun z hz ↦ ?_) ?_
  · have hz' : z ∈ J b := Icc_subset_Icc hs.1 ht.2 hz
    have hh := (h.growth hB hV hM hμ hp hz' hr).trans
      (mul_le_mul_of_nonneg_right (le_growthFactor hp hz' hr) (Real.sqrt_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (by positivity),← he,← mul_assoc,← integral_const_mul]
  refine integral_mono_ae hj (Integrable.const_mul hi _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hK := W.pos
  exact (W.bound z hz).1.trans (by nlinarith [mul_nonneg hK.le (sq_nonneg M)])

end RobustWave
