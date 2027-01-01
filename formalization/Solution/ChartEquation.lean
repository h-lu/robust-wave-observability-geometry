module

public import Solution.ChartTesting

/-! The Dirichlet resolvent solves the localized half-space equation, including the commutator with the chart cutoff, on the whole energy completion. -/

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

theorem source_test (i : Fin n) (φ : 𝓓(H,ℝ)) (U : H₀ hB n) :
    ⟪H₀.value hB n U,Core.valL hB n (R.probe hB i φ)⟫ =
      ∫ y in (H : Set V), R.source (C.zoom hB i U).val y * φ y := by
  refine Core.ind U (isClosed_eq ((H₀.value hB n).continuous.inner (𝕜:=ℝ) continuous_const)
    (((R.source_lower hB).2 φ).comp (continuous_subtype_val.comp (C.zoom hB i).continuous)))
    (fun v ↦ ?_)
  simp only [Function.comp_apply,H₀.value_embed,Piece.zoom_embed]
  exact R.source_core i φ v

set_option maxHeartbeats 900000 in
theorem energy_test (S : Plateau C) (hr : ∀ y, R.θ y ≠ 0 → ∀ᶠ z in 𝓝 y, S.θ z = 1)
    (ha : Medium a) (he : EqOn a C.P.coeff C.K)
    (i : Fin n) (φ : 𝓓(H,ℝ)) (U : H₀ hB n) :
    energyFormH1 a 0 0 (C.zoom hB i U).val (W1p.ofTestFunctionₗ volume H 2 φ) +
      (∫ y in (H : Set V), R.cost (S.wide.zoom hB i U).val y * φ y) =
        ⟪U,Core.embed hB n (R.probe hB i φ)⟫ := by
  obtain ⟨l,L,c,h₁,h₂⟩ := ha.elliptic
  have hc := memLp_energyIntegrand_of_continuous (mu:=volume)
    (fun x ↦ h₁.opNorm_matrixBilinearForm_le (mem_univ x)) h₂.continuous H
  have hd : Continuous (fun v : H₀ hB n ↦ energyFormH1 a 0 0 (C.zoom hB i v).val
      (W1p.ofTestFunctionₗ volume H 2 φ)) := by
    simp_rw [← energyFormH1L_apply hc]
    exact ((energyFormH1L hc).continuous.comp
      (continuous_subtype_val.comp (C.zoom hB i).continuous)).clm_apply continuous_const
  refine Core.ind U (isClosed_eq (hd.add (((R.cost_lower hB).2 φ).comp
    (continuous_subtype_val.comp (S.wide.zoom hB i).continuous)))
    (continuous_id.inner (𝕜:=ℝ) continuous_const)) (fun v ↦ ?_)
  simp only [Pi.add_apply,Function.comp_apply,id_eq,LinearIsometry.inner_map_map,Piece.zoom_embed]
  rw [R.form_eq hB he,←R.cost_core S hr]
  exact v.cut_formula i C.reg (R.smooth φ.contDiff) (fun x hx ↦ R.push_test_zero hB φ hx)

def rhs (S : Plateau C) (i : Fin n) (U W : H₀ hB n) (x : V) :=
  R.source (C.zoom hB i U).val x + -R.cost (S.wide.zoom hB i W).val x

theorem assemble {T S : H1 → V → ℝ} (hT : Lower T) (hS : Lower S) (u v w : H1)
    (he : ∀ φ : 𝓓(H,ℝ), energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume H 2 φ) +
      (∫ y in (H : Set V), S v y * φ y) = ∫ y in (H : Set V), T u y * φ y) :
    Equation a w (fun y ↦ T u y + -S v y) := by
  intro φ
  simp only [←sub_eq_add_neg,sub_mul]
  rw [integral_sub (hT.int u φ) (hS.int v φ)]
  exact eq_sub_of_add_eq (he φ)

set_option maxHeartbeats 900000 in
theorem equation (S : Plateau C) (hr : ∀ y, R.θ y ≠ 0 → ∀ᶠ z in 𝓝 y, S.θ z = 1)
    (ha : Medium a) (he : EqOn a C.P.coeff C.K) (i : Fin n) (U : H₀ hB n) :
    let W := (H₀.value hB n).adjoint (H₀.value hB n U)
    Equation a (C.zoom hB i W).val (R.rhs S i U W) := by
  intro W
  refine assemble (R.source_lower hB) (R.cost_lower hB) (C.zoom hB i U).val
    (S.wide.zoom hB i W).val _ (fun φ ↦ ?_)
  refine (R.energy_test S hr ha he i φ W).trans ?_
  unfold W
  rw [ContinuousLinearMap.adjoint_inner_left,H₀.value_embed]
  exact R.source_test i φ U

end Plateau

end RobustWave
