module

public import Solution.StrongFrames

/-! A limiting path obtained without passing to a pointwise limit of the matrix potentials. The middle state is nonzero by backwards growth. -/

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

variable {a r D : ℝ} {O : Set X} {W : Set (ℝ × X)} {G : ℝ → Lp (Vec n) 2 B.vol}

namespace Endpoint

structure Limit (hB : Admissible B) (b M : ℝ) (O : Set X) (n : ℕ) where
  seq : ℕ → Run hB b M n
  unit : ∀ j, (seq j).size (-b) = 1
  obs : Tendsto (fun j ↦ (seq j).pay (J b ×ˢ O)) atTop (𝓝 0)
  pos : ℝ → Lp (Vec n) 2 B.vol
  vel : H₀ hB n
  cont : ContinuousOn pos (J b)
  strong : TendstoUniformlyOn (fun j ↦ (seq j).U) pos atTop (J b)
  middle : Tendsto (fun j ↦ (seq j).Z 0) atTop (𝓝 vel)
  rep : ℝ × X → Vec n
  path : PathL2 B.vol b rep
  repr : ∀ t ∈ J b, (fun x ↦ rep (t,x)) =ᵐ[B.vol] pos t

theorem limit_of_failure (hB : Admissible B) (hb : 0 < b) (hM : 0 ≤ M)
    (hf : Free B b O n) (h : ¬ OneBall B b (J b ×ˢ O) n M) :
    Nonempty (Limit hB b M O n) := by
  obtain ⟨R,hR,ho⟩ := failure hB hb hM h
  obtain ⟨φ,hφ,hu,hz⟩ := Run.extract R hR
  have he : Tendsto (fun j ↦ (R (φ j)).pay (J b ×ˢ O)) atTop (𝓝 0) := ho.comp hφ.tendsto_atTop
  obtain ⟨h₁,h₂⟩ := Run.cauchy_frames (R ∘ φ) hf he hu hz
  obtain ⟨U,hU,ha⟩ := Run.take_limit _ h₁
  obtain ⟨z,hZ⟩ := cauchySeq_tendsto_of_complete h₂
  have := hB.volumeFacts.finite
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨w,hw,hr⟩ := continuous_l2_rep (neg_le_self hb.le) hU
  exact ⟨R ∘ φ,fun j ↦ hR (φ j),he,U,z,hU,ha,hZ,w,hw,hr⟩

namespace Limit
variable (E₀ : Limit hB b M O n)

include E₀ in
theorem time_zero : 0 ∈ J b := ⟨neg_nonpos.mpr (E₀.seq 0).hb.le,(E₀.seq 0).hb.le⟩

theorem pointwise (ht : t ∈ J b) :
    Tendsto (fun j ↦ (E₀.seq j).U t) atTop (𝓝 (E₀.pos t)) := E₀.strong.tendsto_at ht

theorem nontrivial : 1 ≤ shortFactor b M * stateSize (E₀.pos 0) E₀.vel := by
  refine ge_of_tendsto' ((stateSize_limit (E₀.pointwise E₀.time_zero) E₀.middle).const_mul
    (shortFactor b M)) (fun j ↦ ?_)
  exact (E₀.unit j).symm.trans_le ((E₀.seq j).size_to E₀.time_zero (E₀.seq j).start_time)

theorem limit_pay (W : Set (ℝ × X)) :
    Tendsto (fun j ↦ (E₀.seq j).pay W) atTop (𝓝 (l2 ((slab B.vol b).restrict W) E₀.rep)) := by
  have := hB.volumeFacts.finite
  have hi (j) := (E₀.seq j).path.1
  have hh := slab_limit hi E₀.path.1 (fun j ↦ (E₀.seq j).repr) E₀.repr E₀.strong
  exact restriction_limit hi E₀.path.1 hh W

end Limit

end Endpoint

end RobustWave
