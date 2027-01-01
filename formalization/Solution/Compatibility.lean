module

public import Solution.PrescribedValue
public import Solution.WallFactor
public import Solution.TimeBox

/-! Locality and linearity of the powers of the scalar shifted operator. -/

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


def op (B : Body (d+1) X) (f : X → ℝ) := f - lap B f

def Fits (B : Body (d+1) X) (p : ℕ) (f : X → ℝ) :=
  ∀ j ≤ p, ∀ x ∈ frontier B.D, (op B)^[j] f x = 0

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem smooth (hB : Admissible B) (hf : Nice f) : Nice (op B f) :=
  hf.sub (hB.lap_smooth hf)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem iterate_smooth (hB : Admissible B) (hf : Nice f) (k : ℕ) : Nice ((op B)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact smooth hB ih

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem iterate_sub (hB : Admissible B) (hf : Nice f) (hg : Nice g) (k : ℕ) :
    (op B)^[k] (f-g) = (op B)^[k] f - (op B)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    ext1 x
    simp only [op,Pi.sub_apply,Lorentz.lap_diff B (iterate_smooth hB hf k)
      (iterate_smooth hB hg k)]
    ring

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem iterate_zero (B : Body (d+1) X) (hf : f =ᶠ[𝓝 x] 0) (k : ℕ) :
    (op B)^[k] f =ᶠ[𝓝 x] 0 := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    filter_upwards [ih.eventually_nhds] with y hy
    have hz : lap B (0 : X → ℝ) y = 0 := by
      have hh := Lorentz.lap_scale B (a := fun _ ↦ 0) contMDiff_const 0 y
      simpa using! hh
    change (op B)^[k] f =ᶠ[𝓝 y] 0 at hy
    rw [op,Pi.sub_apply,hy.eq_of_nhds,lap_germ B hy,hz,sub_zero]

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold Iₘ ∞ X] in
theorem Fits.zero (hf : Fits B p f) : ∀ x ∈ frontier B.D, f x = 0 := hf 0 (Nat.zero_le p)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] [IsManifold Iₘ ∞ X] in
theorem Fits.down (hf : Fits B (p+1) f) : Fits B p (op B f) :=
  fun j hj ↦ hf (j+1) (by omega)

end Compatible

end RobustWave
