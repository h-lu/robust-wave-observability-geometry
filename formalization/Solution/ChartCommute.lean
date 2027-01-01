module

public import Solution.ChartCollar
public import Solution.LowerTerms

/-! The geometric commutator in the flattened chart is a compactly supported first-order expression in the larger localization. -/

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


namespace Plateau
variable (R : Plateau C)

omit [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem regular_mul (hf : ∀ y ∈ C.P.e.source, ContDiffAt ℝ ∞ f y) :
    reg (fun x ↦ R.θ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ C.P.e.source
  · exact (R.reg.contDiffAt).mul (hf y h)
  have he : y ∉ tsupport R.θ := fun hy ↦ h (C.loc (interior_subset (R.supp hy)))
  apply contDiffAt_const (c:=(0:ℝ)) |>.congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp he] with z hz
  exact mul_eq_zero_of_left hz _

def source (u : H1) (x : V) := R.θ x * areaFactor B C.P.ψ x * value₁ u x

def cost (u : H1) (x : V) :=
  R.θ x * (areaFactor B C.P.ψ x * (C.χ (C.P.ψ x) + lap B C.χ (C.P.ψ x)) * value₁ u x +
    2 * matrixBilinearForm (C.P.coeff x) (gradient (C.χ ∘ C.P.ψ) x) (W1p.gradient u x))

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem source_lower (hB : Admissible B) : Lower R.source :=
  Lower.val (R.regular_mul (fun _ hy ↦ C.P.factor_reg hB hy))
    (HasCompactSupport.mul_right R.θ_compact)

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem source_order (hB : Admissible B) (hu : Order k (value₁ u)) : Order k (R.source u) :=
  hu.cut (R.regular_mul (fun _ hy ↦ C.P.factor_reg hB hy))
    (HasCompactSupport.mul_right R.θ_compact)

omit [IsManifold 𝓘(ℝ, Vec (m+1)) ∞ X] [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem grad_dd (f : V → ℝ) (i : I) (x : V) : gradient f x i = dd f i x := by
  have hh : ⟪gradient f x,e i⟫ = dd f i x := InnerProductSpace.toDual_symm_apply
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right] at hh
  simpa using hh

omit [T2Space X] [BorelSpace X] [SecondCountableTopology X] in
theorem cost_lower (hB : Admissible B) : Lower R.cost := by
  let b := fun x ↦ areaFactor B C.P.ψ x * (C.χ (C.P.ψ x) + lap B C.χ (C.P.ψ x))
  let c := fun i j x ↦ 2 * (dd (C.χ ∘ C.P.ψ) i x * C.P.coeff x i j)
  have hb : reg (fun x ↦ R.θ x * b x) := R.regular_mul fun y hy ↦
    (C.P.factor_reg hB hy).mul ((C.P.coord_reg hy (C.reg _)).add
      (C.P.coord_reg hy (hB.lap_smooth C.reg _)))
  have hc (i j : I) : reg (fun x ↦ R.θ x * c i j x) := by
    apply R.regular_mul
    intro y hy
    have hh : ContDiffAt ℝ ∞ (dd (C.χ ∘ C.P.ψ) i) y :=
      ((C.P.coord_reg hy (C.reg _)).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact contDiffAt_const.mul (hh.mul (C.P.coeff_reg hB hy i j))
  have he : R.cost = fun u x ↦ R.θ x * b x * value₁ u x +
      ∑ i, ∑ j, R.θ x * c i j x * component u j x := by
    funext u x
    rw [cost,matrixBilinearForm_apply,mul_add]
    unfold b c
    rw [mul_assoc (R.θ x) (_ * _) (value₁ u x)]
    congr 1
    simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,grad_dd]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [component,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
    simp
    ring
  rw [he]
  exact (Lower.val hb (HasCompactSupport.mul_right R.θ_compact)).add
    (Lower.sum fun i _ ↦ Lower.sum fun j _ ↦
      Lower.diff (hc i j) (HasCompactSupport.mul_right R.θ_compact) j)

end Plateau

end RobustWave
