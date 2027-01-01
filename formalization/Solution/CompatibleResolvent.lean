module

public import Solution.Compatibility

/-! Finite compatibility implies exact membership in the prescribed power of the Dirichlet resolvent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Compatible

open Real
variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (d+1)) X]
  [MeasurableSpace X] {B : Body (d+1) X} [IsManifold 𝓘(ℝ,Vec (d+1)) ∞ X] [T2Space X]
  [BorelSpace X] [SecondCountableTopology X] {hB : Admissible B}
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "T" => H₀.value hB n
variable (D : Modes hB n)
open Dirichlet Rays
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₘ" => 𝓘(ℝ,Vec (d+1))
local notation "Iₛ" => ModelWithCorners.prod Iᵣ Iₘ
local notation "Nice" => ContMDiff Iₘ Iᵣ ∞
variable {p j k : ℕ} {a g f r : X → ℝ} {x : X}


theorem adjoint_core (u : Core hB n) : (T).adjoint (Core.shift hB n u) = Core.embed hB n u := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,H₀.inner_embed]
  rfl

theorem Fits.shift (hf : Fits B (p+1) f) (hB : Admissible B) (i : Fin n) (h : Nice f) :
    Core.shift hB n (axisTest hB i h hf.zero) =
      Core.valL hB n (axisTest hB i (smooth hB h) hf.down.zero) := by
  apply Lp.ext
  refine (Core.shift_ae _).trans (EventuallyEq.trans ?_ (Core.valL_ae _).symm)
  filter_upwards with y
  let A := ContinuousLinearMap.toSpanSingleton ℝ (axis i)
  change (A (f y) - lap B (A ∘ f) y) = A (f y - lap B f y)
  rw [lap_map B A (h y),map_sub]

theorem Fits.resolve (hf : Fits B p f) (hB : Admissible B) (i : Fin n) (h : Nice f) :
    ∃ F, Dirichlet.resolve hB n p F = Core.embed hB n (axisTest hB i h hf.zero) := by
  induction p generalizing f with
  | zero => exact ⟨_,adjoint_core _⟩
  | succ p ih =>
    obtain ⟨F,he⟩ := ih hf.down (smooth hB h)
    refine ⟨F,?_⟩
    rw [resolve_step,he,H₀.value_embed,← hf.shift hB i h,adjoint_core]

theorem Fits.original (hf : Fits B p f) (hB : Admissible B) (i : Fin n) (h : Nice f)
    (hp : d+2 ≤ 2*p+2) (Y : Atlas B) :
    ∃ F, Dirichlet.resolve hB n p F = Core.embed hB n (axisTest hB i h hf.zero) ∧
      ∀ x ∈ B.D, Y.paint i (Dirichlet.resolve hB n p F) x = f x := by
  obtain ⟨F,he⟩ := hf.resolve hB i h
  obtain ⟨D⟩ := modes_nonempty hB n
  refine ⟨F,he,fun x hx ↦ ?_⟩
  rw [D.prescribed Y i hp he hx,axisTest_rep]
  simp [onAxis,axis]

end Compatible

end RobustWave
