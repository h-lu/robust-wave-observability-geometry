module

public import Solution.TrialRates

/-! The rapidly small side alternative forces the full central wave, without a cutoff. The previously established stability theorem then controls all coefficient choices. -/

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
  {P : StarFront.Region d} {Q : ι → Batch P} {S : ι → Station P} {c : Bool}

open StarFront
namespace Test
variable (h : Test T Q)
include h

open Batch
variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

variable (hv : Grade W 1 true (fun i ↦ (Q i).side (T.atPt i)))
include hv

omit h hw hv in
theorem small_H {f : ι → ℝ} (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
    (hf : Grade W 1 true f) :
    ∀ᶠ i in R.l, f i < (Q i).H (T.atPt i) / 2 := by
  filter_upwards [(hf.fast rfl).limit.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    W.pos,hw] with i hi hp he
  simp only [normalized,Pi.div_apply,zpow_one,div_lt_iff₀ hp] at hi
  change (Q i).H (T.atPt i) = _ at he
  linarith

theorem main_part :
    ∀ᶠ i in R.l, (Q i).H (T.atPt i)/2 < (Q i).base (T.atPt i) := by
  filter_upwards [small_H hw (h.pool hv).value] with i hi
  simp only [Track.get,H,Pi.add_apply] at hi ⊢
  linarith

theorem uncut : ∀ᶠ i in R.l, ‖(T.atPt i).2-P.p‖ < P.r/2 := by
  filter_upwards [h.main_part hw hv,small_H hw hv,h.active] with i hi hs ha
  by_contra! he
  have hh : (Q i).side (T.atPt i) < (Q i).base (T.atPt i) := hs.trans hi
  by_cases hc : P.coreSet (T.atPt i)
  · have h₁ := (Q i).transition ha he hc
    have h₂ : exp (-1*(Q i).l) ≤ 1 := exp_le_one_iff.mpr (by linarith [(Q i).lpos])
    apply hh.not_ge
    exact (mul_le_of_le_one_left ((Q i).env_pos _).le
        (show shell P (T.atPt i) ≤ 1 from bump.le_one)).trans
      (h₁.trans (mul_le_of_le_one_left ((Q i).side_pos _).le h₂))
  · rw [((Q i).base_out hc).eq_of_nhds,Pi.zero_apply] at hh
    exact hh.not_ge ((Q i).side_pos _).le

theorem central_ratio :
    Poly R (fun i ↦ W.val i / (Q i).env (T.atPt i)) := by
  apply Poly.bdd (C:=2)
  filter_upwards [h.main_part hw hv,h.uncut hw hv,hw,W.pos] with i hi he hh hp
  have h₁ := (Q i).env_pos (T.atPt i)
  rw [abs_of_pos (div_pos hp h₁),div_le_iff₀ h₁]
  rw [((Q i).base_in he).eq_of_nhds] at hi
  change (Q i).H (T.atPt i) = _ at hh
  linarith

variable {u : ι → Coeff P} (hu : ∀ᶠ i in R.l, u i ∈ cube (Index P))
include hu

theorem safe {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω) :
    UnitAt W 0 (T.get fun i ↦ size (flat Ω) ((Q i).trial (u i)) (Q i).H) := by
  have hd : 1 ≤ d := by have := P.dim; omega
  have hc : ∀ᶠ i in R.l, P.coreSet (T.atPt i) :=
    (h.uncut hw hv).mono fun i hi ↦ show ‖(T.atPt i).2-P.p‖ ≤ P.r by linarith [P.radius]
  apply h.setup.stable hd hΩ (h.env_grade hw hc) (h.central_ratio hw hv) hw
  apply (h.waves hu hv).congr
  filter_upwards [h.uncut hw hv] with i hi
  filter_upwards [(Q i).inner_in hi] with z hz
  simp [Batch.trial,hz,Batch.core]

end Test

end Packet

end RobustWave
