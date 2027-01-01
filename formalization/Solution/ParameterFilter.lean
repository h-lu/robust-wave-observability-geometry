module

public import Solution.StripInvisible

/-! The increasing power test restricted to any specified family of allowed parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays

open Lorentz.Repair
variable {g₀ : Fuel → Prop} {j k : ℕ}

def Fuel.Meets (p : Fuel) (g : Fuel → Prop) (j : ℕ) := p.Good j ∧ g p

theorem Fuel.relax (p : Fuel) (h : p.Meets g₀ j) (hk : k ≤ j) : p.Meets g₀ k :=
  ⟨p.good_down h.1 hk,h.2⟩

theorem restricted_test (g₀ : Fuel → Prop) {Y : Type*} (p : Y → Fuel) (d : Y → ℝ)
    {ok : ℕ → Y → Prop}
    (h : ∀ (R : Scale ℕ) (y : ℕ → Y),
      Passage R (p ∘ y) (d ∘ y) → Tendsto id R.l atTop →
      (∀ i, (p (y i)).Meets g₀ i) → (∀ i, 1 ≤ d (y i)) →
      (∀ i, R.ρ i = (p (y i)).scale (d (y i))) → ∀ᶠ i in R.l, ok i (y i)) :
    ∃ n, ∀ y, (p y).Meets g₀ n → 1 ≤ d y → ok n y := by
  let f : {y : Y // g₀ (p y)} → Y := Subtype.val
  obtain ⟨n,hn⟩ := power_test (p ∘ f) (d ∘ f) (ok:=fun k y ↦ ok k (f y))
    (fun R y hh ht hg hd he ↦ h R (f ∘ y) hh ht (fun i ↦ ⟨hg i,(y i).property⟩) hd he)
  exact ⟨n,fun y hy ↦ hn ⟨y,hy.2⟩ hy.1⟩

end Rays

end RobustWave
