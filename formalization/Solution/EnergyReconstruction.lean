module

public import Solution.EnergyApproximation

/-! Recovery of the frozen PDE, energy norm and full trace from a forced energy system with the potential product as its signed source. -/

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

open Traj

omit [IsManifold (Iₑ d) ∞ X] [T2Space X] in
theorem NormalTrace.test {g φ} (h : NormalTrace B b A w q g) (hB : Admissible B)
    (hφ : Test B φ) (ht : t ∈ J b) :
    pair B q t φ = pair B q (-b) φ + impulse B b t A w φ := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  rw [h.2 φ hφ.1 t ht,add_eq_left]
  apply integral_eq_zero_of_ae
  filter_upwards [(slab_support b isClosed_frontier.measurableSet hB.area_ae).filter_mono
    (ae_mono (prefix_le_slab B.area ht))] with z hz
  rw [hφ.2 _ hz.2,inner_zero_right,Pi.zero_apply]

namespace EnergySystem

theorem increment (h : EnergySystem hB b Y P F) (ht : t ∈ J b) :
    T (Y t) - T (Y (-b)) = past b P t := by
  have he := h.weak.first t ht
  rw [past_map ht h.vel] at he
  apply Core.value_ext (hB := hB)
  intro f
  simpa only [Function.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    H₀.value_embed] using congrArg (fun v ↦ ⟪embed hB n f,v⟫) he

theorem dynamics {g : ℝ × X → Vec n} (h : EnergySystem hB b Y P F)
    (hu : ∀ t ∈ J b, (fun x ↦ w (t,x)) =ᵐ[B.vol] T (Y t))
    (hp : ∀ t ∈ J b, (fun x ↦ q (t,x)) =ᵐ[B.vol] P t)
    (hg : NormalTrace B b A w q g) : Dynamics B b A w (pair B q) := by
  intro φ hφ t ht
  refine ⟨?_,hg.test hB hφ ht⟩
  let f := ofTest hB hφ
  have ha : φ =ᵐ[B.vol] valL hB n f := f.valL_ae.symm
  have he : (∫ r in Icc (-b) t, pair B q r φ) = ⟪past b P t,valL hB n f⟫ := by
    rw [← past_inner ht h.vel]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact pair_L2 (hp _ ⟨hr.1,hr.2.trans ht.2⟩) ha
  rw [he,pair,pair,pair_L2 (hu t ht) ha,pair_L2 (hu _ (J_start ht)) ha,
    ← h.increment ht,inner_sub_left]
  abel

theorem fields (h : EnergySystem hB b Y P F) (hb : 0 < b) :
    ∃ (u p : ℝ × X → Vec n) (g : ℝ × X → ℝ), PathH1Zero B b u g ∧ PathL2 B.vol b p ∧
      ∀ t ∈ J b, (fun x ↦ u (t,x)) =ᵐ[B.vol] T (Y t) ∧
        (fun x ↦ p (t,x)) =ᵐ[B.vol] P t ∧
        (fun x ↦ g (t,x)) =ᵐ[B.vol] H₀.len hB n (Y t) ∧
        eNorm B u p g t = Real.sqrt (‖Y t‖^2 + ‖P t‖^2) := by
  have := hB.volumeFacts.finite
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hb' : -b ≤ b := by linarith
  obtain ⟨u,hu,heu⟩ := continuous_l2_rep hb' h.weak.pos
  obtain ⟨p,hp,hep⟩ := continuous_l2_rep hb' h.vel
  obtain ⟨g,hg,heg⟩ := continuous_l2_rep hb'
    ((H₀.len_lip hB n).continuous.comp_continuousOn h.pos)
  refine ⟨u,p,g,h.h1_path hb hu hg heu heg,hp,fun t ht ↦ ⟨heu t ht,hep t ht,heg t ht,?_⟩⟩
  rw [eNorm,l2_norm_of_rep (heu _ ht),l2_norm_of_rep (hep _ ht),
    l2_norm_of_rep (heg _ ht),H₀.energy_decomp,add_right_comm]
  rfl

theorem energy (h : EnergySystem hB b Y P F) (hb : 0 < b)
    (hV : InBall B b M A)
    (hf : ∀ᵐ r ∂timeVol b, (fun x ↦ A (r,x) (T (Y r) x)) =ᵐ[B.vol] F r) :
    ∃ (u p : ℝ × X → Vec n) (g : ℝ × X → ℝ), Energy B b A u p g ∧
      NormalTrace B b A u p (normalOp hB b n h.record) ∧
      ∀ t ∈ J b, (fun x ↦ u (t,x)) =ᵐ[B.vol] T (Y t) ∧
        (fun x ↦ p (t,x)) =ᵐ[B.vol] P t ∧
        (fun x ↦ g (t,x)) =ᵐ[B.vol] H₀.len hB n (Y t) ∧
        eNorm B u p g t = Real.sqrt (‖Y t‖^2 + ‖P t‖^2) := by
  obtain ⟨u,p,g,hu,hp,he⟩ := h.fields hb
  have ht := h.trace hb (q := p) (fun t ht ↦ (he _ ht).2.1) hV hu.1.1
    (fun t ht ↦ (he _ ht).1) (by
      filter_upwards [hf,ae_restrict_mem measurableSet_Icc] with t ht ht'
      refine EventuallyEq.trans ?_ ht
      filter_upwards [(he t ht').1] with x hx
      rw [hx])
  exact ⟨u,p,g,⟨hu,hp,h.dynamics (fun t ht ↦ (he _ ht).1)
    (fun t ht ↦ (he _ ht).2.1) ht⟩,ht,he⟩

end EnergySystem

end RobustWave
