module

public import Solution.EvolutionSystem
public import Solution.PrefixPair

/-! The wall integral for smooth Dirichlet trajectories is determined by initial velocity, forcing and displacement via the spatial Green formula. -/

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
    {F : ℝ → Lp (Vec n) 2 B.vol} {Z : ℝ → H₀ hB n}
local notation "L" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
local notation "H" => H₀ hB n
local notation "𝕞" => Measure.restrict (volume : Measure ℝ) (J b)
open Core

local notation "Iₛ" n:max => ModelWithCorners.prod 𝓘(ℝ, ℝ) (Iₑ n)

namespace Traj
variable (f g : Traj hB n)

variable {φ : X → Vec n} {a c : Lp (Vec n) 2 B.vol}

theorem wall_slice (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ)
    (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) (r : ℝ) :
    (∫ x, ⟪traceD B f.field (r,x),φ x⟫ ∂B.area) =
      (⟪f.acc r,a⟫ + ⟪f.source r,a⟫) - ⟪f.U r,c⟫ := by
  have h := (f.test r).green_normal hB hφ
  have h' : ⟪f.lapTime r,a⟫ = ⟪f.U r,c⟫ + (∫ x, ⟪traceD B f.field (r,x),φ x⟫ ∂B.area)
    := (pair_L2 (f.lapTime_ae r).symm ha.symm).symm.trans
      (h.trans (congrArg (· + _) (pair_L2 (f.U_ae r).symm hc.symm)))
  rw [source,inner_sub_left]
  linarith only [h']

theorem smooth_green (ht : t ∈ J b) (hφ : ContMDiff (Iₑ d) (Iₑ n) ∞ φ)
    (ha : a =ᵐ[B.vol] φ) (hc : c =ᵐ[B.vol] lap B φ) :
    ⟪f.P t,a⟫ = ⟪f.P (-b),a⟫ + (⟪past b f.U t,c⟫ - ⟪past b f.source t,a⟫) +
      prefixPair B.area b t (traceD B f.field) φ := by
  have : IsFiniteMeasure B.area := hB.2.2.2.2.2.2.2.1
  have hm := integrable_L2_pair (hB.traceD_memLp f.reg b)
    (slab_memLp hB.wall_compact hB.area_ae (hφ.continuous.comp continuous_snd).continuousOn 2)
  have hacc : Continuous f.acc := (diff hB n f).P_cont
  have hi : f.P t - f.P (-b) = past b f.acc t := (diff hB n f).increment ht
  have ha' := prefix_integrable ht (hacc.inner (𝕜 := ℝ)
    (continuous_const (y := a))).continuousOn
  have hu' := prefix_integrable ht (f.U_cont.inner (𝕜 := ℝ)
    (continuous_const (y := c))).continuousOn
  have hs' := prefix_integrable ht (f.source_cont.inner (𝕜 := ℝ)
    (continuous_const (y := a))).continuousOn
  simp only [Function.comp_apply] at hm
  rw [prefixPair,prefix_integral ht hm]
  simp_rw [f.wall_slice hφ ha hc]
  have hai : Integrable (fun s ↦ ⟪f.acc s,a⟫ + ⟪f.source s,a⟫)
      (volume.restrict (Icc (-b) t)) := ha'.add hs'
  rw [integral_sub hai hu',integral_add ha' hs',past_inner ht hacc.continuousOn,
    past_inner ht f.source_cont.continuousOn,past_inner ht f.U_cont.continuousOn,← hi,inner_sub_left]
  ring

end Traj

end RobustWave
