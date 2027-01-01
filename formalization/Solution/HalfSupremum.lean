module

public import Solution.HalfTracePoint
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic

/-! Uniform point evaluation on the closed half-space. A single Sobolev embedding constant on the unit ball suffices for all translated restrictions. -/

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


local notation "O" => tangentBall m

theorem le_of_ae {A : Set V} (ha : IsOpen A) (hf : Continuous f) {b : ℝ}
    (h : ∀ᵐ y ∂volume.restrict A, ‖f y‖ ≤ b) {x : V} (hx : x ∈ closure A) :
    ‖f x‖ ≤ b := by
  have he : (fun y ↦ min ‖f y‖ b) =ᵐ[volume.restrict A] (fun y ↦ ‖f y‖) :=
    h.mono (fun _ hh ↦ min_eq_left hh)
  have ht := Measure.eqOn_open_of_ae_eq he ha (hf.norm.min continuous_const).continuousOn
    hf.norm.continuousOn
  exact closure_minimal (t:={y | ‖f y‖ ≤ b})
    (fun _ hy ↦ min_eq_left_iff.mp (ht hy)) (isClosed_le hf.norm continuous_const) hx

theorem ball_bound (hk : m+1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Wkp volume O 2 k, ∀ f : V → ℝ, Continuous f →
      Wkp.value k z =ᵐ[volume.restrict O] f → ‖f 0‖ ≤ C * ‖z‖ := by
  let E := (normalJoin m).symm
  have h : (E '' (O : Set V)).IsLipschitzDomainWith 1 := by
    change (E '' ball (axis 0) 1).IsLipschitzDomainWith 1
    rw [LinearIsometryEquiv.image_ball]
    exact isLipschitzDomainWith_ball _ one_pos one_pos
  have hd : (Module.finrank ℝ V : ℝ≥0) < k * (2:ℝ≥0) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show m+1 < k*2 by omega)
  have : Fact (1 ≤ ((2:ℝ≥0):ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨T,hT⟩ := Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith_image E
    (Ω:=O) h isBounded_ball hd
  refine ⟨‖T‖,norm_nonneg _,fun z f hf he ↦ le_of_ae (O).isOpen hf ?_ tangent_touch⟩
  filter_upwards [ae_restrict_mem (O).isOpen.measurableSet,he,
    ae_restrict_of_ae (hT z)] with y hy h' ht
  erw [← h',← ht hy]
  exact ((T z).norm_apply_le _).trans (T.le_opNorm z)

def Checks (m k : ℕ) (C : ℝ) :=
  0 ≤ C ∧ ∀ (U : Wkp volume (upper m) 2 k) (f : Vec (m+1) → ℝ),
    ContDiff ℝ k f → Wkp.value k U =ᵐ[volume.restrict (upper m)] f →
    ∀ x ∈ closedHalf m, ‖f x‖ ≤ C * ‖U‖

theorem estimate (hk : m+1 ≤ k) : ∃ C, Checks m k C := by
  obtain ⟨C,hC,h⟩ := ball_bound hk
  refine ⟨C*(k+1:ℝ),by positivity,fun U f hf he x hx ↦ ?_⟩
  obtain ⟨z,hz,hb⟩ := local_ball hf he x hx
  have hh := (h z _ (hf.continuous.comp (continuous_const.add continuous_id)) hz).trans
    (mul_le_mul_of_nonneg_left hb hC)
  simpa only [Function.comp_apply,Pi.add_apply,id_eq,add_zero,←mul_assoc] using hh

end WallSobolev

end RobustWave
