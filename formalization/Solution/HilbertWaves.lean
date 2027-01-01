module

public import Solution.WeakSystem

/-! Hilbert-space equations for all weak solutions and energy solutions with any bounded, jointly essentially measurable matrix field. -/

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

structure WavePath (hB : Admissible B) (b : ℝ) (A : Potential X n) (w : ℝ × X → Vec n)
    (U : ℝ → Lp (Vec n) 2 B.vol) (Z : ℝ → H₀ hB n)
    (F : ℝ → Lp (Vec n) 2 B.vol) (M : ℝ) : Prop extends WeakSystem hB b U Z F where
  repr : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] U t
  applied : ∀ᵐ t ∂Measure.restrict (volume : Measure ℝ) (J b),
    (fun x ↦ A (t,x) (w (t,x))) =ᵐ[B.vol] F t
  bound : ∀ᵐ t ∂Measure.restrict (volume : Measure ℝ) (J b), ‖F t‖ ≤ M * ‖U t‖

theorem Dynamics.hilbert (h : Dynamics B b A w v) (hV : InBall B b M A)
    (hM : 0 ≤ M) (hw : PathL2 B.vol b w)
    (hU : ContinuousOn U (J b)) (hu : ∀ r ∈ J b, (fun x ↦ w (r,x)) =ᵐ[B.vol] U r)
    (hZ : ContinuousOn Z (J b))
    (hz : ∀ r ∈ J b, ∀ g : Core hB n, ⟪Z r,embed hB n g⟫ = v r g.rep) :
    ∃ F, WavePath hB b A w U Z F M := by
  obtain ⟨D⟩ := modes_nonempty hB n
  obtain ⟨F,hF,he,hn,_⟩ := hV.l2_source D hM hw hu
  exact ⟨F,⟨hU,hZ,hF,fun _ ↦ h.first_path hu hZ hz,
    fun _ ↦ h.second_path hV hw.1 hU hu hz hF he⟩,hu,he,hn⟩

theorem Weak.hilbert (h : Weak B b A w v) (hB : Admissible B)
    (hV : InBall B b M A) (hM : 0 ≤ M) :
    ∃ U Z F, WavePath hB b A w U Z F M ∧
      ∀ t ∈ J b, (∀ g : Core hB n, ⟪Z t,embed hB n g⟫ = v t g.rep) ∧
        xNorm B w v t = Real.sqrt (‖U t‖ ^ 2 + ‖Z t‖ ^ 2) := by
  obtain ⟨U,Z,hU,hZ,he⟩ := h.realize hB
  obtain ⟨F,hF⟩ := h.2.2.hilbert hV hM h.1 hU (fun r hr ↦ (he _ hr).1)
    hZ (fun r hr ↦ (he _ hr).2.1)
  exact ⟨U,Z,F,hF,fun t ht ↦ (he t ht).2⟩

theorem Energy.hilbert {p : ℝ × X → Vec n} {g : ℝ × X → ℝ}
    (h : Energy B b A w p g) (hB : Admissible B) (hV : InBall B b M A) (hM : 0 ≤ M) :
    ∃ (Y : ℝ → H₀ hB n) (P F : ℝ → Lp (Vec n) 2 B.vol),
      ContinuousOn Y (J b) ∧ ContinuousOn P (J b) ∧
      WavePath hB b A w (H₀.value hB n ∘ Y) ((H₀.value hB n).adjoint ∘ P) F M ∧
      ∀ t ∈ J b, (fun x ↦ p (t,x)) =ᵐ[B.vol] P t ∧
        eNorm B w p g t = Real.sqrt (‖Y t‖ ^ 2 + ‖P t‖ ^ 2) := by
  obtain ⟨Y,P,hY,hP,he⟩ := h.realize hB
  have hz (r : ℝ) (hr : r ∈ J b) (f : Core hB n) :
      ⟪(H₀.value hB n).adjoint (P r),embed hB n f⟫ = pair B p r f.rep := by
    rw [ContinuousLinearMap.adjoint_inner_left,H₀.value_embed,pair]
    exact (pair_L2 (he _ hr).2.1 f.valL_ae.symm).symm
  obtain ⟨F,hF⟩ := h.2.2.hilbert hV hM h.1.1
    ((H₀.value hB n).continuous.comp_continuousOn hY) (fun r hr ↦ (he _ hr).1)
    ((H₀.value hB n).adjoint.continuous.comp_continuousOn hP) hz
  exact ⟨Y,P,F,hY,hP,hF,fun t ht ↦ (he t ht).2⟩

end RobustWave
