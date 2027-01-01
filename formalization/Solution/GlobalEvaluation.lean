module

public import Solution.ResolventEvaluation

/-! A common extension operator on the original manifold. We reconstruct by a finite partition and use only values of the chart lifts at the chosen Sobolev order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

open Metric Real TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal Distributions Gradient
variable {m : ℕ}
local notation "V" => Vec (m+1)
local notation "I" => Fin (m+1)
local notation "e" => EuclideanSpace.basisFun I ℝ
local notation "H" => upper m
local notation "μ₊" => Measure.restrict (volume : Measure V) H
local notation "H1" => W1p volume H 2
local notation "H₀₁" => W1p0 volume H 2
local notation "Hs" k:max => Wkp volume H 2 k
local notation "value₁" => W1p.value
local notation "reg" => ContDiff ℝ ∞
local notation "Weak" => HasWeakLineDerivOn volume H
variable {k l : ℕ} {K : Set (Vec (m+1))} {f g h : Vec (m+1) → ℝ} {w u : W1p volume (upper m) 2}
  {a : Vec (m+1) → Matrix (Fin (m+1)) (Fin (m+1)) ℝ} {i j : (Fin (m+1))} {v : Vec (m+1)}
variable {D : Fin (m+1) → W1p volume (upper m) 2}

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Vec (m+1)) X] [MeasurableSpace X]
    {B : Body (m+1) X} [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X]
    [SecondCountableTopology X] {n : ℕ} {C : Piece B} {hB : Admissible B}
    {x : X} {y : Vec (m+1)}
open WallSobolev

open Dirichlet
local notation "Iₘ" => 𝓘(ℝ, Vec (m+1))
local notation "L₂" => Lp (Vec n) 2 B.vol
local notation "Hₙ" => H₀ hB n
variable {p : ℕ} {U : H₀ hB n}


namespace Plateau
variable (R : Plateau C)

omit [T2Space X] [BorelSpace X] [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X]
  [SecondCountableTopology X] in
theorem scale (f : V → ℝ) (x : X) : R.push f x = R.push 1 x * f (C.P.ψ.symm x) := by
  by_cases h : x ∈ C.P.ψ.target
  · simp [push,h]
  simp [R.zero_out h]

theorem operator (hB : Admissible B) (i : Fin n) (hk : m+2+k ≤ 2*p+2) :
    ∃ A : X → L₂ →L[ℝ] ℝ, ContMDiff Iₘ 𝓘(ℝ, L₂ →L[ℝ] ℝ) k A ∧
      ∀ x F, A x F = R.push (C.showAt i (resolve hB n p F)) x := by
  obtain ⟨A,ha,he⟩ := C.op_exists hB i hk
  refine ⟨fun x ↦ R.push 1 x • A (C.P.ψ.symm x),fun x ↦ ?_,fun x F ↦ ?_⟩
  · by_cases h : x ∈ C.P.ψ.target
    · have h₁ := (R.smooth contDiff_const (f:=1) x).of_le (m:=k) (by simp)
      have h₂ := (ha.contMDiff (C.P.ψ.symm x)).comp x
        ((C.P.regψ_inv h).of_le (m:=k) (by simp))
      exact h₁.smul h₂
    apply contMDiffAt_const (c:=(0:L₂ →L[ℝ] ℝ)) |>.congr_of_eventuallyEq
    filter_upwards [R.outside h 1] with z hz
    rw [hz,Pi.zero_apply,zero_smul]
  rw [smul_apply,smul_eq_mul,he]
  exact (R.scale _ x).symm

end Plateau

namespace Dirichlet

structure Atlas (B : Body (m+1) X) where
  parts : Finset B.D
  patch : parts → Piece B
  mask : ∀ j, Plateau (patch j)
  unity : ∀ x ∈ B.D, ∑ j, (patch j).χ x = 1

omit [BorelSpace X] in
theorem atlas_exists (hB : Admissible B) : Nonempty (Atlas B) := by
  obtain ⟨T,P,h⟩ := hB.pieces
  exact ⟨⟨T,P,fun j ↦ Classical.choice (P j).plateau,h⟩⟩

namespace Atlas
variable (Y : Atlas B)

def paint (i : Fin n) (U : Hₙ) (x : X) : ℝ :=
  ∑ j, (Y.mask j).push ((Y.patch j).showAt i U) x

theorem paint_op (hB : Admissible B) (i : Fin n) (hk : m+2+k ≤ 2*p+2) :
    ∃ A : X → L₂ →L[ℝ] ℝ, ContMDiff Iₘ 𝓘(ℝ, L₂ →L[ℝ] ℝ) k A ∧
      ∀ x F, A x F = Y.paint i (resolve hB n p F) x := by
  choose A ha he using fun j ↦ (Y.mask j).operator hB i hk
  exact ⟨fun x ↦ ∑ j, A j x,ContMDiff.sum fun j _ ↦ ha j,fun x F ↦ by
    rw [sum_apply,paint]
    exact Finset.sum_congr rfl fun j _ ↦ he j x F⟩

theorem smooth (i : Fin n) (h : Regular U) : ContMDiff Iₘ 𝓘(ℝ, ℝ) ∞ (Y.paint i U) :=
  ContMDiff.sum fun j _ ↦ (Y.mask j).smooth (h.showAt _ i)

theorem wall (i : Fin n) (h : Regular U) (hx : x ∈ frontier B.D) : Y.paint i U x = 0 :=
  Finset.sum_eq_zero fun j _ ↦ (Y.mask j).push_zero hB (h.zero _ i) hx

end Atlas
end Dirichlet

end RobustWave
