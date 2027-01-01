module

public import Solution.Multiplier
public import Solution.SlabPair

/-! Represent the exact space-time impulse by two Bochner integrals, keeping the closed time prefix and permitting arbitrary smooth traces of the spatial test. -/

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

omit [IsManifold (Iₑ d) ∞ X] in
theorem slab_pair_int (h : VolumeFacts B) (hw : MemLp w 2 (slab B.vol b))
    {φ : X → Vec n} (hφ : Continuous φ) :
    Integrable (fun z ↦ ⟪w z,φ z.2⟫) (slab B.vol b) := by
  have := h.finite
  exact integrable_L2_pair hw
    (slab_memLp h.compact h.ae_mem (hφ.comp continuous_snd).continuousOn 2)

theorem impulse_L2 (hB : Admissible B) (ht : t ∈ J b)
    (hV : InBall B b M A) (hw : MemLp w 2 (slab B.vol b))
    (hU : ContinuousOn U (J b)) (hu : ∀ r ∈ J b, (fun x ↦ w (r,x)) =ᵐ[B.vol] U r)
    (hF : MemLp F 2 𝕞)
    (he : ∀ᵐ r ∂𝕞, (fun x ↦ A (r,x) (w (r,x))) =ᵐ[B.vol] F r)
    {φ : X → Vec n} (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ)
    {a c : L} (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) :
    impulse B b t A w φ = ⟪∫ r in Icc (-b) t, U r,c⟫ - ⟪∫ r in Icc (-b) t, F r,a⟫ := by
  have hfin := hB.volumeFacts.finite
  have : IsFiniteMeasure 𝕞 := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have h₁ := slab_pair_int hB.volumeFacts hw (hB.lap_smooth hφ).continuous
  have h₂ := slab_pair_int hB.volumeFacts (hV.memLp_mul hw) hφ.continuous
  have h₃ : ∀ᵐ r ∂𝕞, (fun x ↦ w (r,x)) =ᵐ[B.vol] U r :=
    (ae_restrict_mem measurableSet_Icc).mono hu
  have h := prefix_le_slab B.vol ht
  rw [impulse,integral_sub (h₁.mono_measure h) (h₂.mono_measure h),
    pair_prefix ht h₁ (hU.integrableOn_compact isCompact_Icc) h₃ hc.symm,
    pair_prefix ht h₂ (hF.integrable (by norm_num)) he ha.symm]

end RobustWave
