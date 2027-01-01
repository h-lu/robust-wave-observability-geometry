module

public import Solution.BandSweep

/-! A single admissible cost on each swept band, with polynomial growth along every sweep. -/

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
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool} {J : ι → ℝ} {Ω : Set (Vec d)}

open StarFront
namespace Sweep
variable (h : Sweep R Q J)
include h

theorem clear (hΩ : SmoothDomain Ω) :
    Affordable R (fun i K ↦ ∀ x, P.band (J i) x → (Q i).Clear x K) := by
  apply h.thin.uniform (D:=fun i ↦ {x | P.band (J i) x})
    (F:=fun i x ↦ (Q i).Clear x) (fun _ _ _ _ hk hi ↦ hi.relax hk)
  intro x hx
  obtain ⟨_,T,rfl,ht,hw⟩ := h.track (x:=x) (hx.mono fun _ hi ↦ band_in hi)
  exact ht.clear hw hΩ

theorem measured (hΩ : SmoothDomain Ω) :
    Affordable R (fun i K ↦ ∀ x, zone P (J i) x → ∀ u ∈ cube (Index P), ∀ k,
      Measured Ω (Q i) x u k K) := by
  apply h.thin.uniform (D:=fun i ↦ {x | zone P (J i) x})
    (F:=fun i x K ↦ ∀ u ∈ cube (Index P), ∀ k, Measured Ω (Q i) x u k K)
    (fun _ _ _ _ hk hi u hu k ↦ (hi u hu k).relax hk)
  intro x hx
  obtain ⟨_,T,rfl,ht,hw⟩ := h.track (x:=x) hx
  apply h.thin.uniform (D:=fun _ ↦ cube (Index P))
    (F:=fun i u K ↦ ∀ k, Measured Ω (Q i) (T.atPt i) u k K)
    (fun _ _ _ _ hk hi k ↦ (hi k).relax hk)
  intro u hu
  have he := h.thin.uniform (D:=fun _ ↦ univ)
    (F:=fun i k ↦ Measured Ω (Q i) (T.atPt i) (u i) k)
    (fun _ _ _ _ hk hi ↦ hi.relax hk) (fun k _ ↦ ht.measured hw hu hΩ k)
  exact he.mono (Eventually.of_forall fun _ _ hk k ↦ hk k (mem_univ _))

theorem license (hΩ : SmoothDomain Ω) :
    Affordable R (fun i ↦ (Q i).License Ω (J i)) := by
  obtain ⟨b,hb,h₁⟩ := h.measured hΩ
  obtain ⟨a,ha,h₂⟩ := h.clear hΩ
  have hs : Poly R (fun i ↦ J i/P.τ) := by
    simp only [div_eq_mul_inv]
    exact h.bands.mul (Poly.const R _)
  refine ⟨_,poly_max (Poly.const R (max 10 P.M))
    (poly_max hs (poly_max ha (hb.mul (Poly.const R ((d:ℝ)+1))))),?_⟩
  filter_upwards [h₁,h₂] with i h₁ h₂
  constructor
  · exact (le_max_left ..).trans (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_left ..)
  · exact (le_max_left ..).trans (le_max_right ..)
  · intro x hx
    exact (h₂ x hx).relax (((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..))
  · intro x hx u hu k
    apply (h₁ x hx u hu k).relax
    rw [le_div_iff₀ (by positivity)]
    exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

theorem cost (hΩ : SmoothDomain Ω) :
    (∀ᶠ i in R.l, available ((Q i).License Ω (J i))) ∧
    Poly R (fun i ↦ (least ((Q i).License Ω (J i)) : ℝ)) :=
  (h.license hΩ).canonical (fun _ _ _ hk hi ↦ hi.relax hk)

end Sweep

end Packet

end RobustWave
