module

public import Solution.SmallExterior
public import Solution.BandPowers

/-! Separating algebraic mass growth from the larger scale used to measure the central region. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Recovery.Compass.Plan

open Real Rays Select
variable {p : Fuel} {α β a c b N : ℝ} {j k : ℕ}


open Packet Lorentz.Repair
variable {ι : Type*} {R S : Scale ι} {P : ι → Fuel} {f : ι → ℝ}

def Slow (p : Fuel) := ∀ k, p.Good k → p.N^k ≤ p.μ

theorem qualified.mass_top (h : qualified R P) : Tendsto (fun i ↦ (P i).N) R.l atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨n,hn⟩ := exists_nat_ge a
  filter_upwards [h n] with i hi
  apply hn.trans
  apply le_trans _ (P i).amplifies
  linarith only [hi.2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (log_nonneg (P i).one)]

theorem rapid_to_small (h : Rapid R f) (hl : S.l = R.l) (hp : Poly R S.ρ) : Rapid S f := by
  intro j
  let n := (-j).toNat
  apply Below.relax (e:=-(n:ℤ)) _ (by unfold n; omega)
  unfold Lorentz.Repair.Below
  rw [hl]
  have ht := S.pos
  rw [hl] at ht
  filter_upwards [(h.mul (hp.pow n)) 0,ht] with i hi hn
  rw [zpow_neg,zpow_natCast,←one_div,le_div_iff₀ (pow_pos hn _)]
  rwa [zpow_zero,Pi.mul_apply,Pi.pow_apply,abs_mul,abs_of_pos (pow_pos hn _)] at hi

theorem Rates.small (h : Rates R P) (hu : Poly R (fun i ↦ (P i).μ))
    (hs : ∀ᶠ i in R.l, Slow (P i)) :
    ∃ S, Rates S P ∧ Slower S R := by
  let S : Scale ι := ⟨R.l,fun i ↦ (P i).N,h.finite.mass_top⟩
  obtain ⟨m,hm⟩ := hu
  refine ⟨S,⟨h.thin,h.finite,Poly.scale S,rapid_to_small h.decay rfl h.mass⟩,rfl,m,?_⟩
  rintro f ⟨j,hj⟩
  filter_upwards [hj,S.one,hm,hs,h.finite j.toNat] with i hi hn hh h₁ h₂
  apply hi.trans
  apply le_trans (zpow_le_zpow_right₀ hn (show j ≤ (j.toNat:ℤ) by omega))
  rw [zpow_natCast]
  exact (h₁ _ h₂).trans ((le_abs_self _).trans hh)

end Recovery.Compass.Plan

end RobustWave
