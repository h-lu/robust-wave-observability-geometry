module

public import Solution.VaryingFields

/-! The ultrafilter alternative between a reciprocal of polynomial size and decay faster than all powers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet

open Lorentz.Repair
variable {ι : Type*} {R : Scale ι} {W : Weight R} {p q : ι → ℝ}

theorem dichotomy (h : Thin R) (W : Weight R) (p : ι → ℝ) :
    UnitAt W 0 p ∨ Rapid R p := by
  rw [UnitAt,normalized_zero]
  rcases h.split (fun i ↦ p i = 0) with he|he
  · exact Or.inr ((Rapid.zero R).congr (he.mono fun _ hi ↦ hi.symm))
  by_cases hu : Poly R p⁻¹
  · exact Or.inl ⟨he,hu⟩
  exact Or.inr (h.inverse he hu)

theorem incompatible (h : Thin R) (hu : UnitAt W 0 p) (hp : Rapid R p) : False := by
  have := h.live
  rw [UnitAt,normalized_zero] at hu
  have hm := (hp.mul hu.2).limit
  have ht : Tendsto (fun _ ↦ (1:ℝ)) R.l (𝓝 0) := by
    apply hm.congr'
    filter_upwards [hu.1] with i hi
    exact mul_inv_cancel₀ hi
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem small_square (hq : Rapid R q) (hh : ∀ᶠ i in R.l, p i ^ 2 ≤ q i) : Rapid R p := by
  intro j
  filter_upwards [hq (j+j),hh,R.pos] with i hi he hp
  rw [zpow_add₀ hp.ne',←sq] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact he.trans ((le_abs_self _).trans hi)

theorem sandwiched {a b : ι → ℝ} (ha : Rapid R a) (hb : Rapid R b)
    (hl : ∀ᶠ i in R.l, a i ≤ p i) (hu : ∀ᶠ i in R.l, p i ≤ b i) : Rapid R p := by
  intro j
  filter_upwards [ha j,hb j,hl,hu] with i h₁ h₂ h₃ h₄
  exact abs_le.mpr ⟨(abs_le.mp h₁).1.trans h₃,h₄.trans (abs_le.mp h₂).2⟩

theorem sq_decay (hp : Rapid R p) : Rapid R (fun i ↦ p i ^ 2) :=
  (hp.mul hp.poly).congr (Eventually.of_forall fun _ ↦ (sq _).symm)

end Packet

end RobustWave
