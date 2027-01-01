module

public import Solution.SliceExists
public import Solution.EnergyModes
public import Solution.PathRealization
public import Solution.SquareBound

/-! The full measurable matrix potential applied to the given displacement defines a strongly measurable L²-valued path. The bound is the essential Euclidean operator norm. -/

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

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem InBall.memLp_mul (h : InBall B b M A) (hw : MemLp w 2 (slab B.vol b)) :
    MemLp (fun z ↦ A z (w z)) 2 (slab B.vol b) := by
  have hc : Continuous (fun p : (Vec n →L[ℝ] Vec n) × Vec n ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hw.of_le_mul (c := M) (hc.comp_aestronglyMeasurable (h.1.prodMk hw.aestronglyMeasurable))
    (h.2.mono fun z hz ↦ (A z).le_of_opNorm_le hz _)

theorem InBall.l2_source (h : InBall B b M A)
    (D : Modes hB n) (hM : 0 ≤ M) (hw : PathL2 B.vol b w)
    (hu : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] U t) :
    ∃ F : ℝ → L, MemLp F 2 𝕞 ∧
      (∀ᵐ t ∂𝕞, (fun x ↦ A (t,x) (w (t,x))) =ᵐ[B.vol] F t) ∧
      (∀ᵐ t ∂𝕞, ‖F t‖ ≤ M * ‖U t‖) ∧
      l2 𝕞 F = l2 (slab B.vol b) (fun z ↦ A z (w z)) := by
  have hfin := hB.volumeFacts.finite
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨F,hF,he,hn⟩ := section_exists D.b (h.memLp_mul hw.1)
  refine ⟨F,hF,he,?_,hn⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Icc,Measure.ae_ae_of_ae_prod h.2] with t ht ht' ht''
  rw [← l2_norm_of_rep ht,← l2_norm_of_rep (hu t ht')]
  apply l2_dominated ((Lp.memLp _).ae_eq ht.symm).aestronglyMeasurable (hw.slice ht') hM
  exact ht''.mono fun x hx ↦ (A (t,x)).le_of_opNorm_le hx _

end RobustWave
