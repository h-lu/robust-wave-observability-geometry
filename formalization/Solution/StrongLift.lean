module

public import Solution.HalfBootstrap
public import Mathlib.Analysis.Normed.Operator.Banach

/-! The closed graph theorem turns qualitative regularity into continuous Sobolev-valued linear maps. -/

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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem lift_through (T : E →L[ℝ] G) (S : F →L[ℝ] G) (hi : Function.Injective S)
    (h : ∀ x, ∃ y, S y = T x) :
    ∃ L : E →L[ℝ] F, ∀ x, S (L x) = T x := by
  choose a ha using h
  let g : E →ₗ[ℝ] F := {
    toFun := a
    map_add' := fun x y ↦ hi (by rw [ha,map_add,map_add,ha,ha])
    map_smul' := fun r x ↦ hi (by rw [ha,map_smul,map_smul,ha]; rfl) }
  have hc : Continuous g := by
    refine g.continuous_of_seq_closed_graph (fun z x y hx hy ↦ hi ?_)
    have h₁ := (S.continuous.tendsto y).comp hy
    have h₂ := (T.continuous.tendsto x).comp hx
    exact (tendsto_nhds_unique h₁ (h₂.congr (fun j ↦ (ha (z j)).symm))).trans (ha x).symm
  exact ⟨⟨g,hc⟩,ha⟩

theorem smooth_lift (T : E →L[ℝ] H₀₁) (hT : ∀ x, Order k (value₁ (T x).val)) :
    ∃ L : E →L[ℝ] Hs k, ∀ x, Wkp.value k (L x) = value₁ (T x).val := by
  let T' : E →L[ℝ] Lp ℝ 2 μ₊ := W1p0.valueL.comp T
  have he (x : E) : T' x = value₁ (T x).val := W1p0.valueL_apply (T x)
  have hi : Function.Injective (Wkp.valueL (mu:=volume) (Omega:=H) (p:=2) k) := by
    intro U W h
    rw [Wkp.valueL_apply,Wkp.valueL_apply] at h
    exact Wkp.ext k h
  have hh (x : E) : ∃ y : Hs k, Wkp.valueL k y = T' x := by
    obtain ⟨U,hU⟩ := hT x
    exact ⟨U,by rw [Wkp.valueL_apply,he]; exact Lp.ext hU⟩
  simpa only [Wkp.valueL_apply,he] using lift_through T' _ hi hh

end WallSobolev

end RobustWave
