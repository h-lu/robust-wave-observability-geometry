module

public import Solution.HalfTangentBall
public import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification

/-! Approximate a compactly supported half-space Sobolev state to arbitrary order by globally smooth test functions, using a normal translation before mollification. -/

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


theorem inward (r : ℝ) (x : V) (hx : x ∈ H) :
    closedBall (x + r • axis 0) r ⊆ (H : Set V) := by
  intro z hz
  have h := (PiLp.norm_apply_le (z - (x + r • axis 0)) 0).trans
    (show ‖z - (x + r • axis 0)‖ ≤ r from (dist_eq_norm z (x + r • axis 0) ▸
      (show dist z (x + r • axis 0) ≤ r from hz)))
  simp [PiLp.sub_apply,axis,Real.norm_eq_abs,abs_le] at h
  change 0 < z 0
  change 0 < x 0 at hx
  linarith

theorem smooth_dense (U : Hs k) (hK : IsCompact K)
    (hh : Held (Wkp.value k U) K) :
    ∃ (u : ℕ → Hs k) (f : ℕ → V → ℝ), Tendsto u atTop (𝓝 U) ∧
      ∀ j, reg (f j) ∧ HasCompactSupport (f j) ∧ Wkp.value k (u j) =ᵐ[μ₊] f j := by
  let r := fun j : ℕ ↦ (1/2:ℝ)^j
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let φ := fun j ↦ (⟨r j/2,r j,by unfold r; positivity,
    by have : 0 < r j := by unfold r; positivity
       linarith⟩ : ContDiffBump (0:V))
  have ht : Tendsto (fun j ↦ r j • (axis 0 : V)) atTop (𝓝 0) := by
    simpa using hr.smul_const (axis 0 : V)
  have h := Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift
    (by norm_num) hK (phi:=φ) hr ht (fun j x hx ↦ Or.inl (inward _ x hx)) k U hh
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp h
  choose z hz using hu
  refine ⟨u,fun j ↦ z j,hl,fun j ↦ ⟨(z j).contDiff,(z j).hasCompactSupport,?_⟩⟩
  rw [←hz j]
  exact Wkp.value_restrictL_ofTestFunctionₗ_ae le_top k _

end WallSobolev

end RobustWave
