module

public import Solution.VolterraResponse

/-! The actual bounded operator field acts on continuous L²-valued paths. This predicate keeps the forcing equation at the level of almost-everywhere spatial representatives. -/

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

def Acts (B : Body d X) (b : ℝ) (A : Potential X n)
    (U F : ℝ → Lp (Vec n) 2 B.vol) : Prop :=
  ∀ᵐ r ∂timeVol b, (fun x ↦ A (r,x) (U r x)) =ᵐ[B.vol] F r

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem Acts.sub {Q : ℝ → Lp (Vec n) 2 B.vol}
    (h : Acts B b A U F) (g : Acts B b A P Q) : Acts B b A (U-P) (F-Q) := by
  filter_upwards [h,g] with t ht ht'
  filter_upwards [ht,ht',Lp.coeFn_sub (U t) (P t),Lp.coeFn_sub (F t) (Q t)] with x hx hy hu hf
  rw [Pi.sub_apply,Pi.sub_apply,hu,hf,Pi.sub_apply,Pi.sub_apply,map_sub,hx,hy]

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] [SecondCountableTopology X] [BorelSpace X] in
theorem Acts.bound (h : Acts B b A U F) (hv : InBall B b M A)
    (hfin : IsFiniteMeasure B.vol) (hM : 0 ≤ M) :
    ∀ᵐ r ∂timeVol b, ‖F r‖ ≤ M * ‖U r‖ := by
  filter_upwards [h,Measure.ae_ae_of_ae_prod hv.2] with t ht ht'
  rw [← l2_norm_of_rep ht,← l2_norm_of_rep (p := U t) (Filter.EventuallyEq.refl _ _)]
  exact l2_dominated ((Lp.memLp _).ae_eq ht.symm).aestronglyMeasurable (Lp.memLp _) hM
    (ht'.mono fun x hx ↦ (A (t,x)).le_of_opNorm_le hx _)

theorem InBall.acts (hV : InBall B b M A) (hB : Admissible B)
    (hb : -b ≤ b) (hM : 0 ≤ M) (hu : ContinuousOn U (J b)) :
    ∃ F : TimeL2 b L, Acts B b A U F := by
  have := hB.volumeFacts.finite
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨w,hw,he⟩ := continuous_l2_rep hb hu
  obtain ⟨D⟩ := modes_nonempty hB n
  obtain ⟨F,hF,hf,_⟩ := hV.l2_source D hM hw he
  refine ⟨hF.toLp F,?_⟩
  filter_upwards [hf,ae_restrict_mem measurableSet_Icc,hF.coeFn_toLp] with t ht ht' heq
  rw [heq]
  refine EventuallyEq.trans ?_ ht
  filter_upwards [he t ht'] with x hx
  rw [hx]

theorem WavePath.acts (h : WavePath hB b A w U Z F M) : Acts B b A U F := by
  filter_upwards [h.applied,ae_restrict_mem measurableSet_Icc] with t ht ht'
  refine EventuallyEq.trans ?_ ht
  filter_upwards [h.repr t ht'] with x hx
  rw [hx]

end RobustWave
