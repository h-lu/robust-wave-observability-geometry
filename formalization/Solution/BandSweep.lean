module

public import Solution.BandLicense

/-! Tests of whole bands. Points may move arbitrarily within the thickened band. Bounded spacetime support supplies the limiting flat chart. -/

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

structure Sweep (R : Scale ι) (Q : ι → Batch P) (J : ι → ℝ) : Prop where
  thin : Thin R
  high : ∀ᶠ i in R.l, 1 ≤ J i
  scale : ∀ᶠ i in R.l, R.ρ i = (Q i).scale (J i)
  decay : ∀ a : ℝ, 0 < a → Rapid R (fun i ↦ exp (-a*(Q i).l*J i))

namespace Sweep
variable (h : Sweep R Q J)
include h

theorem bands : Poly R J := by
  apply (Poly.scale _).mono
  filter_upwards [h.high,h.scale] with i hj hi
  have hp := zero_le_one.trans hj
  rw [hi,abs_of_nonneg hp]
  apply le_trans _ (le_abs_self _)
  exact le_mul_of_one_le_left hp (by linarith [(Q i).large])

theorem test (hx : ∀ᶠ i in R.l, zone P (J i) (T.atPt i)) : Test T Q := by
  refine ⟨h.thin,hx.mono fun _ hi ↦ hi.1,?_,?_,?_⟩
  · filter_upwards [h.scale,hx] with i hi ha
    rw [hi]
    have hw := (Q i).scale_high (Region.m_gt ha.1.2).le
    have hu : (Q i).scale (J i) ≤ 2*(Q i).scale (P.m (T.atPt i)) := by
      unfold Batch.scale
      linarith only [mul_le_mul_of_nonneg_left ha.2.1 (Q i).μpos.le]
    nlinarith
  · apply ((Poly.const R 4).mul (Poly.scale R)).mono
    filter_upwards [h.scale,hx] with i hi ha
    rw [Pi.mul_apply,hi,abs_of_pos ((Q i).scale_pos (Region.m_gt ha.1.2).le)]
    apply le_trans _ (le_abs_self _)
    unfold Batch.scale
    linarith only [mul_le_mul_of_nonneg_left ha.2.2 (Q i).μpos.le]
  · intro a ha
    apply (h.decay (a/2) (half_pos ha)).mono
    filter_upwards [hx] with i hi
    rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hi.2.1 (mul_pos ha (Q i).lpos).le]

theorem track {x : ι → Flat d} (hx : ∀ᶠ i in R.l, zone P (J i) (x i)) :
    ∃ W : Weight R, ∃ T : Track d (Vec d) W, T.atPt = x ∧ Test T Q ∧
      T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val := by
  let W : Weight R := ⟨fun i ↦ (Q i).H (x i),hx.mono fun i hi ↦ (Q i).H_pos hi.1⟩
  have hm : ∀ᶠ i in R.l, x i ∈ closedBall 0 P.M := by
    filter_upwards [hx] with i hi
    rw [mem_closedBall,dist_zero_right]
    exact hi.1.norm
  obtain ⟨y,_,hy⟩ := h.thin.compact (isCompact_closedBall ..) hm
  exact ⟨W,⟨x,y,hy⟩,rfl,h.test hx,EventuallyEq.rfl⟩

end Sweep

end Packet

end RobustWave
