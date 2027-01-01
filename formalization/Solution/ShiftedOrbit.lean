module

public import Solution.LaunchCover
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Projection and translation estimates for the auxiliary one-dimensional orbits. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery

open Layer
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ}
local notation "V" => Vec d
local notation "I" => Fin d
local notation "e" => @axis d
variable {f g r a b w : Vec d → ℝ} {x y z u v : Vec d}
open Rays Real Lorentz.Repair
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k j : ℕ}
  {F : Site d → H →L[ℝ] ℝ} {W : ℝ → H} {A : ℝ → ℝ → H} {K O : Set (Site d)}
  {N M t : ℝ} {e₀ : ℝ → ℝ}


def rebase (W : ℝ → H) (t : ℝ) (z : Site d) := W (z.1-t)
theorem rebase_reg (h : Sm W) (t : ℝ) : Sm (rebase (d:=d) W t) :=
  h.comp (contDiff_fst.sub contDiff_const)

theorem rebase_le (h : Sm W) (t : ℝ) (z : Site d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (rebase W t) z‖ ≤ ‖iteratedDeriv k W (z.1-t)‖ := by
  let F := ContinuousLinearMap.fst ℝ ℝ (Vec d)
  let g := fun s ↦ W (s-t)
  have hg : Sm g := h.comp (contDiff_id.sub contDiff_const)
  change ‖iteratedFDeriv ℝ k (g ∘ F) z‖ ≤ _
  rw [F.iteratedFDeriv_comp_right hg z (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    show iteratedDeriv k g = _ from iteratedDeriv_comp_sub_const k W t]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]; exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))

def OrbitBound (A : ℝ → ℝ → H) (M : ℝ) (e₀ : ℝ → ℝ) :=
  (∀ N, Sm (A N)) ∧ (∀ N, 0 < e₀ N) ∧
    ∀ k : ℕ, ∀ᶠ N in atTop, ∀ t, |t| ≤ M → ‖iteratedDeriv k (A N) t‖ ≤ N^(k+4)*e₀ N

theorem OrbitBound.on_range (h : OrbitBound A M e₀) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ j ≤ k, ∀ t, |t| ≤ M →
      ‖iteratedDeriv j (A N) t‖ ≤ N^(k+4)*e₀ N := by
  have hh := eventually_all.mpr fun i : Fin (k+1) ↦ h.2.2 i
  filter_upwards [hh,eventually_ge_atTop 1] with N hN hn j hj t ht
  exact (hN ⟨j,Nat.lt_succ_of_le hj⟩ t ht).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn (Nat.add_le_add_right hj _)) (h.2.1 _).le)

theorem large_on_compact {G : Site d → H} (hK : IsCompact K)
    (hg : ∀ z ∈ K, ContDiffAt ℝ k G z) :
    ∀ᶠ N : ℝ in atTop, ∀ z ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j G z‖ ≤ N := by
  have hh (j : Fin (k+1)) :
      ∀ᶠ N : ℝ in atTop, ∀ z ∈ K, ‖iteratedFDeriv ℝ j G z‖ ≤ N := by
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f:=iteratedFDeriv ℝ j G)
      (fun z hz ↦ ((hg z hz).continuousAt_iteratedFDeriv (by exact_mod_cast (Nat.le_of_lt_succ j.isLt))).continuousWithinAt)
    exact (eventually_ge_atTop C).mono fun _ hn z hz ↦ (hC z hz).trans hn
  exact (eventually_all.mpr hh).mono fun _ hn z hz j hj ↦ hn ⟨j,Nat.lt_succ_of_le hj⟩ z hz

end Recovery

end RobustWave
