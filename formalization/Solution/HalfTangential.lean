module

public import Solution.HalfVanishing

/-! Tangential derivatives of compactly supported Dirichlet functions retain the zero trace. We use strong H² approximation by smooth odd functions. -/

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


theorem dd_vanish (hf : reg f) (hz : ∀ x : V, x 0 = 0 → f x = 0) (hj : j ≠ 0)
    (x : V) (hx : x 0 = 0) : dd f j x = 0 := by
  refine ((hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e j)).unique ?_
  change HasDerivAt (fun t : ℝ ↦ f (x + t • e j)) 0 0
  have h : (fun t : ℝ ↦ f (x + t • e j)) = fun _ ↦ (0 : ℝ) := by
    funext t
    exact hz _ (by simp [hx,EuclideanSpace.basisFun_apply,hj.symm])
  rw [h]
  exact hasDerivAt_const _ _

local notation "G" => Wkp (volume : Measure V) ⊤ 2 2

def derivHalf (j : I) : G →L[ℝ] H1 :=
  (W1p.restrictL (show H ≤ ⊤ from le_top)).comp (Wkp.lineDerivL (e j) 1)

theorem derivHalf_weak {Z : G} (he : Wkp.value 2 Z =ᵐ[μ₊] f) (j : I) :
    Weak f (value₁ (derivHalf j Z)) (e j) := by
  have hw := ((Wkp.hasWeakLineDerivOn_lineDerivL (e j) 1 Z).mono
    (show H ≤ ⊤ from le_top)).congr_ae he
  rw [Wkp.value_one] at hw
  exact hw.congr_ae_deriv (W1p.value_restrictL_ae le_top _).symm

theorem dd_weak (hf : reg f) (j : I) : Weak f (dd f j) (e j) :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    (locallyIntegrableOn_of_locallyIntegrable_restrict hf.continuous.locallyIntegrable)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (dd_smooth hf j).continuous.locallyIntegrable)
    (fun x _ ↦ (hf.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)

theorem Rows.tangent {u : H₀₁} (h : Rows u.val D) (hK : IsCompact K)
    (hh : Held (value₁ u.val) K) (hu : Order 2 (value₁ u.val)) (hj : j ≠ 0) :
    D j ∈ w1p0Submodule volume H 2 := by
  obtain ⟨W,hW⟩ := hu
  have he : Wkp.lowerOrder 1 W = u.val := by
    apply W1p.ext_value
    apply Lp.ext
    erw [Wkp.value_succ 1,Wkp.value_one] at hW
    exact hW
  obtain ⟨Z,z,f,hZ,hz,hfz⟩ := dirichlet_approx he
  have hl := ((derivHalf j).continuous.tendsto Z).comp hz
  rw [show derivHalf j Z = D j from W1p.ext_value
    (Lp.ext ((derivHalf_weak hZ j).ae_eq (h j)))] at hl
  refine mem_of_limit hK (h.held hK hh j) hl fun n ↦ ?_
  obtain ⟨hf,hf0,hfn⟩ := hfz n
  exact ⟨dd (f n) j,(dd_smooth hf j).continuous,dd_vanish hf hf0 hj,
    (derivHalf_weak (ae_restrict_of_ae hfn) j).ae_eq (dd_weak hf j)⟩

end WallSobolev

end RobustWave
