module

public import Solution.HalfPointDerivative
public import Solution.LinearFamilyDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Uniformly bounded operators realizing point evaluation on a compactly supported Sobolev family and their spatial derivatives. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace WallSobolev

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

open Reflect
local notation "D₊" => closedHalf m
local notation "L" => Lp ℝ 2 μ₊
variable {U Z : Wkp volume (upper m) 2 k} {x : Vec (m+1)} {C : ℝ} {b : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] Wkp volume (upper m) 2 k}
    {S : E →L[ℝ] Wkp volume (upper m) 2 (k+1)}
    {A : Vec (m+1) → E →L[ℝ] ℝ}
    {D : Fin (m+1) → Vec (m+1) → E →L[ℝ] ℝ}
local notation "Op" => E →L[ℝ] ℝ


def Realizes (T : E →L[ℝ] Hs k) (b : ℕ) (A : V → Op) :=
  ∀ x u, A x u = readout b (Wkp.value k (T u)) x

def Bounded (A : V → Op) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖A x‖ ≤ C

theorem exists_ev (hT : ∀ u, Compact (T u)) (hk : m+1 ≤ k) (b : ℕ) :
    ∃ A, Realizes T b A ∧ Bounded A := by
  obtain ⟨C,hc⟩ := estimate hk
  have hC := hc.1
  have hB := budget_nonneg b
  let M := ((1+budget b)*C)*‖T‖
  have hm : 0 ≤ M := by unfold M; positivity
  let a := fun x : V ↦ (⟨⟨fun u ↦ readout b (Wkp.value k (T u)) x,by
    intro u v
    rw [map_add,read_add (hT _) (hT _) hk,Pi.add_apply]⟩,by
    intro r u
    change readout b (Wkp.value k (T (r • u))) x = r • readout b (Wkp.value k (T u)) x
    rw [map_smul,read_smul (hT _) hk,Pi.smul_apply]⟩ : E →ₗ[ℝ] ℝ)
  have ha (x : V) (u : E) : ‖a x u‖ ≤ M * ‖u‖ := by
    refine (hc.read_bound (hT u) hk b x).trans ?_
    unfold M
    rw [mul_assoc ((1+budget b)*C)]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm u) (by positivity)
  exact ⟨fun x ↦ (a x).mkContinuous M (ha x),fun _ _ ↦ rfl,M,hm,
    fun x ↦ ContinuousLinearMap.opNorm_le_bound _ hm (ha x)⟩

def step (S : E →L[ℝ] Hs (k+1)) (i : I) : E →L[ℝ] Hs k :=
  (Wkp.lineDerivL (e i) k).comp S

def combine (D : I → V → Op) (x : V) : V →L[ℝ] Op :=
  ∑ i, (EuclideanSpace.proj i : V →L[ℝ] ℝ).smulRight (D i x)

theorem combine_apply (D : I → V → Op) (x y : V) : combine D x y = ∑ i, y i • D i x := by
  simp only [combine,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

theorem combine_flip (D : I → V → Op) (x : V) (u : E) :
    (combine D x).flip u = Reflect.cov (fun i ↦ D i x u) := by
  ext y
  rw [ContinuousLinearMap.flip_apply,combine_apply,Reflect.cov_apply,sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply,smul_eq_mul,mul_comm]

theorem point (hS : ∀ u, Compact (S u)) (hk : m+1 ≤ k) (ha : Realizes S b A)
    (hd : ∀ i, Realizes (step S i) (index b i) (D i)) :
    PointDiff A (combine D) := by
  intro x u
  simp_rw [combine_flip,fun i ↦ hd i x u,fun z ↦ ha z u]
  exact derivative (hS u) hk b x

end WallSobolev

end RobustWave
