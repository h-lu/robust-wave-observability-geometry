module

public import Solution.Oscillation

/-! The uncut packets have polynomial jets. Their Klein–Gordon defects decay to every order on the transport patch. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {ι : Type*} {R : Scale ι} {W : Weight R} {P : Track d (Vec d) W}
  {K N : ι → ℝ} {p c : ι → Flat d} {v : ι → Vec d}
  {F G : ι → Flat d → ℂ}

open Aperture StarFront

theorem scaled_const {a : ι → ℝ} (P : Track d (Vec d) W) (h : Rapid R a) :
    CJets P 0 true (fun i _ ↦ (a i : ℂ)) := by
  apply CJets.real (f := fun i _ ↦ a i)
  exact bound_constant P (Grade.quick (by simpa using h))

structure Regime (P : Track d (Vec d) W) (K N : ι → ℝ) (p c : ι → Flat d) : Prop where
  growth : ∀ᶠ i in R.l, R.ρ i ≤ K i
  poly : Poly R K
  high : ∀ᶠ i in R.l, K i ^ 4 ≤ -(p i).1
  phase : Poly R (fun i ↦ ‖p i‖)
  speedBound : ∀ᶠ i in R.l, ‖speed (p i)‖ ≤ 1
  dispersion : ∀ᶠ i in R.l, form (p i) (p i) = -((N i)^2)
  patch : ∀ᶠ i in R.l, place (K i) (speed (p i)) (c i) (P.atPt i) ∈ closedBall 0 2

def physical (K : ℝ) (p c : Flat d) := packet (order d K) K p c

namespace Regime
variable (h : Regime P K N p c)
include h

theorem admissible (n : ℕ) : ∀ᶠ i in R.l, 1 ≤ K i ∧ n ≤ order d (K i) ∧
    Budget d (order d (K i)) (K i) ∧ |ratio (K i) (p i).1| ≤ 1 := by
  have hl := tendsto_atTop_mono' R.l h.growth R.large
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    (order_large d |>.comp hl).eventually (eventually_ge_atTop n),
    hl.eventually (order_budget d),h.high] with i hi ho hb hh
  exact ⟨hi,ho,hb,(ratio_small hi hh).trans (inv_le_one_of_one_le₀ hi)⟩

theorem amp (f : ι → Profile d) (hf : ∀ i, Sm (f i))
    (hb : ∀ i, 1 ≤ K i → |ratio (K i) (p i).1| ≤ 1 → Budget d (order d (K i)) (K i) →
      ∀ m ≤ order d (K i), ∀ x ∈ closedBall 0 2, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ K i) :
    CJets P 0 false (fun i ↦ f i ∘ place (K i) (speed (p i)) (c i)) := by
  apply poly_pull P (Eventually.of_forall hf) (Eventually.of_forall fun _ ↦ place_reg ..)
    (fun _ _ ↦ place_der ..) (lift_poly h.poly h.speedBound)
  intro n
  apply h.poly.mono
  filter_upwards [h.admissible n,h.patch] with i hi hx
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (by linarith [hi.1] : 0 ≤ K i)]
  exact hb i hi.1 hi.2.2.2 hi.2.2.1 n hi.2.1 _ hx

theorem field : CJets P 0 false (fun i ↦ physical (K i) (p i) (c i)) := by
  exact (carrier_poly P h.phase).mul (h.amp
    (fun i ↦ series d (order d (K i)) (ratio (K i) (p i).1)) (fun i ↦ series_reg ..)
    (fun i _ hl hb m hm ↦ (hb m hm).1 _ hl))

theorem residual :
    CJets P 0 true (fun i ↦ error (N i) (physical (K i) (p i) (c i))) := by
  have hl := h.amp (fun i ↦ squareP (term d (order d (K i))))
    (fun i ↦ squareP_reg (term_reg ..)) (fun i _ _ hb m hm ↦ (hb m hm).2)
  have hr := scaled_const P (rapid_ratio d h.growth h.high)
  have ha := CJets.constant P (h.poly.pow 2)
  apply ((carrier_poly P h.phase).mul ((ha.mul hr).mul hl)).congr
  filter_upwards [h.admissible 0,h.high,h.dispersion] with i hi hh he
  have hi' : 0 < K i := by linarith [hi.1]
  have ht : (p i).1 ≠ 0 := by linarith [show 0 < K i^4 by positivity]
  funext z
  rw [physical,packet_error _ hi'.ne' ht he]
  simp only [Pi.mul_apply,Pi.pow_apply,Complex.ofReal_pow,Function.comp_apply,ratio]
end Regime

end Packet

end RobustWave
