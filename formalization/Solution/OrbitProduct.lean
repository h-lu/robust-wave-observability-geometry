module

public import Solution.ShiftedOrbit

/-! Operator-norm bounds for every derivative order on compact subsets of a chart. -/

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


theorem OrbitBound.eval (h : OrbitBound A M e₀) (hK : IsCompact K)
    (ho : IsOpen O) (hs : K ⊆ O) (hF : ∀ z ∈ O, ContDiffAt ℝ k F z) :
    ∀ᶠ N : ℝ in atTop, ∀ z ∈ K, ∀ t : ℝ, |z.1-t| ≤ M →
      ‖iteratedFDeriv ℝ k (fun y ↦ F y (A N (y.1-t))) z‖ ≤ N^(k+6)*e₀ N := by
  have hf : ContDiffOn ℝ k F O := fun z hz ↦ (hF z hz).contDiffWithinAt
  filter_upwards [h.on_range k,large_on_compact hK (fun z hz ↦ hF z (hs hz)),
    eventually_ge_atTop (2^k : ℝ),eventually_ge_atTop 1] with N hn hc h₂ h₁ z hz t ht
  have hn' : 0 < N := zero_lt_one.trans_le h₁
  have hh := norm_iteratedFDerivWithin_clm_apply hf
    ((rebase_reg (d:=d) (h.1 N) t).of_le (by simp)).contDiffOn ho.uniqueDiffOn (hs hz)
    (n:=k) le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ ho (hs hz)] at hh
  apply hh.trans
  have he := h.2.1 N
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * N * (N^(k+4)*e₀ N) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc z hz i (Nat.le_of_lt_succ
        (Finset.mem_range.mp hi))) (by positivity))
        ((rebase_le (h.1 N) t z (k-i)).trans (hn _ (Nat.sub_le k i) _ ht))
        (norm_nonneg _) (by positivity)
    _ = 2^k * N * (N^(k+4)*e₀ N) := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_ofNat (R:=ℝ) (n:=2),
        ←Nat.cast_pow,←Nat.sum_range_choose,Nat.cast_sum]
    _ ≤ N * N * (N^(k+4)*e₀ N) := by gcongr
    _ = _ := by ring

end Recovery

end RobustWave
