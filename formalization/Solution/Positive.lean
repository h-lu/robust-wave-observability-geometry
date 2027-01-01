module

public import Solution.WindowEstimates
public import Solution.Detection

/-! Sufficiency in Theorems 1.1 and 2.4, including the uniform-in-size bounds and the quantifier order of the two margin statements. -/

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

variable {O : Set X} {W G : Set (ℝ × X)}

theorem Static.upper (h : Static B b O) (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen B.D O) :
    ∃ W₀, Margin B.D O W₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → XEstimate B b (J b ×ˢ W₀) V (upperCost C M) := by
  obtain ⟨O₀,ho,hs⟩ := h.fixed_margin hB hw
  obtain ⟨C,hC,hc⟩ := Lorentz.displacement_cost hB hb (Lorentz.cylinder_open ho.1)
    (Lorentz.static_moving hs)
  exact ⟨O₀,ho,C,hC,fun M hM n _ ↦ hc M hM n⟩

theorem Static.withMargin (h : Static B b O) (hB : Admissible B)
    (hb : 0 < b) (hw : RelOpen B.D O) (hn : 0 < n) : WithMargin B b O n := by
  obtain ⟨O₀,ho,C,hC,hc⟩ := h.upper hB hb hw
  exact ⟨O₀,ho,AllBalls.of_cost hC (fun M hM ↦ hc M hM n hn)⟩

theorem Static.detectsSmooth (h : Static B b O) (hB : Admissible B)
    (hb : 0 < b) (hw : RelOpen B.D O) : DetectsSmooth B b O :=
  (h.withMargin hB hb hw (Nat.zero_lt_one)).detectsSmooth hB hb Nat.zero_lt_one

theorem Moving.upper (h : Moving B b W G) (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (volumeBase B b) W) (hg : RelOpen (wallBase B b) G) :
    ∃ W₀ G₀, Margin (volumeBase B b) W W₀ ∧ Margin (wallBase B b) G G₀ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ n : ℕ, 0 < n → ∀ V : Potential X n,
        InBall B b M V → HasTraces B b V ∧ EEstimate B b W₀ G₀ V (upperCost C M) ∧
          (G = ∅ → XEstimate B b W₀ V (upperCost C M)) := by
  obtain ⟨W₀,G₀,hW,hG,hh⟩ := h.fixed_margin hB hw hg
  have ho := volume_open_closed hW.1
  obtain ⟨C,hC,he⟩ := Lorentz.energy_cost hB hb ho hG.1 hh
  refine ⟨W₀,G₀,hW,hG,?_⟩
  by_cases h' : G = ∅
  · have hg' : G₀ = ∅ := subset_empty_iff.mp ((subset_closure.trans hG.2.2).trans_eq h')
    rw [hg'] at hh
    obtain ⟨D,hD,hx⟩ := Lorentz.displacement_cost hB hb ho hh
    refine ⟨max C D,lt_max_of_lt_left hC,fun M hM n _ V hV ↦
      ⟨hV.hasTraces hB hb hM, (he M hM n V hV).mono_cost ?_,
        fun _ ↦ (hx M hM n V hV).mono_cost ?_⟩⟩
    · exact upperCost_mono hC.le (le_max_left _ _) hM
    exact upperCost_mono hD.le (le_max_right _ _) hM
  exact ⟨C,hC,fun M hM n _ V hV ↦
    ⟨hV.hasTraces hB hb hM,he M hM n V hV,fun heq ↦ (h' heq).elim⟩⟩

theorem Moving.energy (h : Moving B b W G) (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (volumeBase B b) W) (hg : RelOpen (wallBase B b) G) (hn : 0 < n) :
    MovingEnergy B b W G n := by
  obtain ⟨W₀,G₀,hW,hG,C,hC,hh⟩ := h.upper hB hb hw hg
  exact ⟨W₀,G₀,hW,hG,fun M hM ↦ ⟨_,upperCost_pos hC M,fun V hV ↦
    ⟨(hh M hM n hn V hV).1,(hh M hM n hn V hV).2.1⟩⟩⟩

theorem Moving.displacement (h : Moving B b W G) (hB : Admissible B) (hb : 0 < b)
    (hw : RelOpen (volumeBase B b) W) (hg : RelOpen (wallBase B b) G)
    (he : G = ∅) (hn : 0 < n) :
    ∃ W₀, Margin (volumeBase B b) W W₀ ∧ AllBalls B b W₀ n := by
  obtain ⟨W₀,_,hW,_,C,hC,hh⟩ := h.upper hB hb hw hg
  exact ⟨W₀,hW,AllBalls.of_cost hC fun M hM V hV ↦ (hh M hM n hn V hV).2.2 he⟩

end RobustWave
