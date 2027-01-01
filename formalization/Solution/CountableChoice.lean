module

public import Solution.ChoiceLower

/-! One simultaneous choice for countably many sets, with an explicit lower bound in each. No independence is required between the failure events. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module Real
variable {d : ℕ} {I : Type*} {r s a b K L τ : ℝ}
variable {S : Set (Flat d)} {F : Flat d → (I → ℝ) → Reading d} {μ c : ℝ}

def cutoff (d : ℕ) (K μ : ℝ) :=
  let r := μ / firstCharge d K
  let L := 4*K/r
  let t := μ / nextCharge d L
  ((r*t)^2/(4*(1+L)^2))^2

def failure (K μ : ℝ) (S : Set (Flat d)) (F : Flat d → (I → ℝ) → Reading d) :=
  {u ∈ cube I | ∃ x ∈ S, (F x u).size ≤ cutoff d K μ}

theorem risk_level (h : Site K S F) (hμ : μ ∈ Ioc 0 1) :
    risk (failure K μ S F) ≤ 2*μ := by
  let r := μ / firstCharge d K
  let L := 4*K/r
  let t := μ / nextCharge d L
  have hk := h.high
  have hp : 0 < K := by linarith
  obtain ⟨hr,hr',_⟩ := budget (n := finrank ℝ (Flat d)) hk (A := K) (by linarith)
    (B := 4*K^2) (by positivity) hμ (τ := r) rfl
  have hkl : K ≤ L := by unfold L; rw [le_div_iff₀ hr]; nlinarith
  have hl := hk.trans hkl
  obtain ⟨ht,ht',_⟩ := budget (n := finrank ℝ (Row d)) hl (A := 3*L^2) (by nlinarith)
    (B := 2*price L) (by have := price_pos hl; positivity) hμ (τ := t) rfl
  have hs : failure K μ S F ⊆ firstRisk r S F ∪ nextRisk t L S F := by
    rintro u ⟨hu,x,hx,hs⟩
    rcases le_or_gt ‖(F x u).row‖ r with hh | hh
    · exact Or.inl ⟨hu,x,hx,hh⟩
    exact Or.inr ⟨hu,x,hx,Reading.detect hk ⟨hr,hr'⟩ ⟨ht,ht'⟩ rfl rfl
      (h.bounds u hu x hx).2 hs hh⟩
  rw [two_mul]
  exact (risk_mono hs).trans (risk_union.trans
    (add_le_add (h.first hμ rfl) ((h.relax hkl).second hμ rfl)))

theorem risk_count {J : Type*} [Countable J] (D : J → Set (I → ℝ)) {m : J → ℝ}
    (hs : Summable m) (hm : ∀ j, risk (D j) ≤ m j) :
    risk (⋃ j, D j) ≤ ∑' j, m j := by
  have hpos (j) := (risk_nonneg _).trans (hm j)
  unfold risk Measure.real
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hpos)
  rw [ENNReal.ofReal_tsum_of_nonneg hpos hs,preimage_iUnion]
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hpos j)).mpr (hm j))

theorem simultaneous {J : Type*} [Countable J] {K μ : J → ℝ} {S : J → Set (Flat d)}
    {F : J → Flat d → (I → ℝ) → Reading d}
    (h : ∀ j, Site (K j) (S j) (F j)) (hμ : ∀ j, μ j ∈ Ioc 0 1)
    (hs : Summable μ) (ht : 2 * ∑' j, μ j < 1) :
    ∃ u ∈ cube I, ∀ j, ∀ x ∈ S j, cutoff d (K j) (μ j) < (F j x u).size := by
  have hr := risk_count _ (hs.mul_left 2) (fun j ↦ risk_level (h j) (hμ j))
  rw [tsum_mul_left] at hr
  obtain ⟨u,hu,hg⟩ := choose (hr.trans_lt ht)
  exact ⟨u,hu,fun j x hx ↦ lt_of_not_ge fun he ↦
    hg (mem_iUnion.mpr ⟨j,hu,x,hx,he⟩)⟩

end Select

end RobustWave
