module

public import Solution.ReachLimits

/-! Bounds for the total mass by the supremum of the state norm, without removing either time face. -/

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
namespace Lorentz
variable {g : ℝ × X → ℝ} {k : ℝ × X → Vec n} {W₀ G₀ : Set (ℝ × X)}

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold (Iₑ d) ∞ X] in
theorem global_error {L₀ I : ℝ} {u₀ : ℝ → ℝ}
    (hf : IntegrableOn (fun t ↦ u₀ t^2) (J b))
    (he : (∫ t in J b, u₀ t^2) = I)
    (hp : ∀ t ∈ J b, 0 ≤ u₀ t) (hu : ∀ t ∈ J b, u₀ t ≤ L₀) :
    I ≤ volume.real (J b)*L₀^2 := by
  have : IsFiniteMeasure (timeVol b) := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [← he,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae hf (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact pow_le_pow_left₀ (hp t ht) (hu t ht) 2

omit [IsManifold (Iₑ d) ∞ X]

theorem weak_error {L₀ : ℝ} (hB : Admissible B) (hb : 0 < b)
    (h : Weak B b A w v) (hl : ∀ t ∈ J b, xNorm B w v t ≤ L₀) :
    l2 μ w ^ 2 ≤ volume.real (J b)*L₀^2 := by
  have ha : -b ≤ b := by linarith
  obtain ⟨hf,he⟩ := h.1.local_average hB.volumeFacts (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  rw [show Icc (-b) b = J b from rfl,Measure.restrict_eq_self_of_ae_mem (slab_mem hB b)] at he
  refine global_error hf he (fun t _ ↦ l2_nonneg _ _) (fun t ht ↦ le_trans ?_ (hl t ht))
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem energy_error {L₀ : ℝ} (hB : Admissible B) (hb : 0 < b)
    (h : Energy B b A w q g) (hl : ∀ t ∈ J b, eNorm B w q g t ≤ L₀) :
    eMass B b w q g univ ≤ volume.real (J b)*L₀^2 := by
  have ha : -b ≤ b := by linarith
  obtain ⟨hf,he⟩ := energy_average h hB.volumeFacts (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  rw [show Icc (-b) b = J b from rfl,Measure.restrict_eq_self_of_ae_mem (slab_mem hB b)] at he
  simp only [eMass,Measure.restrict_univ]
  exact global_error hf he (fun t _ ↦ Real.sqrt_nonneg _) hl

end Lorentz

end RobustWave
