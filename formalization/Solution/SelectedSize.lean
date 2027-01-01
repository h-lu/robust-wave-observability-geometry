module

public import Solution.OneArray

/-! Polynomial invertibility of the actual four-generator size for the selected field, including at moving bands. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {T : Track d (Vec d) W}
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool} {J : ι → ℝ} {Ω : Set (Vec d)} {j : ι → ℕ}

open StarFront

theorem band_at {x : Flat d} (hx : P.Active x) : P.band ((⌊P.m x - 1⌋₊ : ℝ)+1) x := by
  have ht := Region.m_gt hx.2
  refine ⟨hx,by simp,?_,?_⟩
  · linarith [Nat.floor_le (by linarith : 0 ≤ P.m x-1)]
  · linarith [Nat.lt_floor_add_one (P.m x-1)]

theorem Batch.Chosen.size_pos {A : Batch P} {u : Coeff P} (h : A.Chosen Ω u)
    {x : Flat d} (hx : P.Active x) : 0 < size (flat Ω) (A.trial u) A.H x := by
  rw [←A.size_at hx.2]
  rcases h.lower _ x (band_at hx) with hh|hh
  · exact (cutoff_pos d (h.ready.license _).high (share_mem _).1).trans hh
  · exact lt_of_le_of_ne (Batch.size_nonneg _) (fun he ↦ by rw [←he,mul_zero] at hh; norm_num at hh)

namespace Sweep
variable (h : Sweep R Q (fun i ↦ (j i:ℝ)+1))
include h

theorem inv_share : Poly R (fun i ↦ share (j i))⁻¹ := by
  apply ((Poly.const R reserve).mul (h.bands.pow 2)).congr
  exact Eventually.of_forall fun i ↦ by simp [share,allowance,mul_comm]

theorem unit (hΩ : SmoothDomain Ω) {u : ι → Coeff P}
    (hu : ∀ᶠ i in R.l, (Q i).Chosen Ω (u i))
    (hx : ∀ᶠ i in R.l, P.band ((j i:ℝ)+1) (T.atPt i)) :
    UnitAt W 0 (T.get fun i ↦ size (flat Ω) ((Q i).trial (u i)) (Q i).H) := by
  have hp : Poly R (fun i ↦ (Q i).price Ω (j i)) := (h.cost hΩ).2
  let f := T.get fun i ↦ size (flat Ω) ((Q i).trial (u i)) (Q i).H
  have hh : ∀ᶠ i in R.l, cutoff d ((Q i).price Ω (j i)) (share (j i)) < f i ∨
      1 ≤ (Q i).price Ω (j i)*f i := by
    filter_upwards [hu,hx] with i hi hh
    simp only [f,Track.get]
    rw [←(Q i).size_at hh.1.2]
    exact hi.lower _ _ hh
  rcases h.thin.or hh with h₁|h₂
  · apply unit_of_cutoff d hp h.inv_share
    filter_upwards [hu,h₁] with i hi he
    exact ⟨(hi.ready.license _).high,(share_mem _).1,he⟩
  · exact UnitAt.lower W hp h₂
end Sweep

end Packet

end RobustWave
