module

public import Solution.UniformCost

/-! A single polynomial bound on a family from all divergent tests, with no countability hypothesis on the parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet

open Lorentz.Repair

theorem uniform_power {X : Type*} {D : X → Prop} {k f : X → ℝ}
    (h : ∀ (R : Scale ℕ), Thin R → ∀ a : ℕ → X, (∀ᶠ i in R.l, D (a i)) →
      (∀ i, k (a i) = R.ρ i) → Poly R (fun i ↦ f (a i))) :
    ∃ n : ℕ, ∀ x, D x → n ≤ k x → f x ≤ k x ^ n := by
  by_contra! hn
  choose a ha hk hf using hn
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ht : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hb : Tendsto (fun i ↦ k (a i)) (U : Filter ℕ) atTop :=
    (tendsto_atTop_mono hk tendsto_natCast_atTop_atTop).mono_left ht
  let R : Scale ℕ := ⟨U,fun i ↦ k (a i),hb⟩
  obtain ⟨j,hj⟩ := h R ⟨U,rfl⟩ a (Eventually.of_forall ha) (fun _ ↦ rfl)
  have hj' : ∀ᶠ i in R.l, j.toNat ≤ i := (eventually_ge_atTop _).filter_mono ht
  have : R.l.NeBot := Ultrafilter.neBot U
  obtain ⟨i,hh,hi,h₂⟩ := (hj.and (hj'.and R.one)).exists
  apply (hf i).not_ge
  apply ((le_abs_self _).trans hh).trans
  change R.ρ i ^ j ≤ R.ρ i ^ i
  rw [←zpow_natCast]
  exact zpow_le_zpow_right₀ h₂ (by omega)

end Packet

end RobustWave
