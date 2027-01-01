module

public import Solution.CoreOverlap

/-! Weighted central estimates and the rapid transition regime. -/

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
theorem kernel_decay (hc : ∀ᶠ i in R.l, P.coreSet (T.atPt i)) (a : ℝ) (ha : 0 < a) :
    Rapid R (fun i ↦ exp (-a*(Q i).N)) := by
  have hp := P.radius
  apply (h.cost_decay (hc.mono fun _ hi ↦ Region.core_m hi) (a/P.r^2) (by positivity)).mono
  filter_upwards with i
  rw [abs_of_pos (exp_pos _),abs_of_pos (exp_pos _),exp_le_exp]
  have hl : (Q i).l ≤ (Q i).N * P.r^2 := by linarith [(Q i).rate,(Q i).lpos]
  field_simp
  linarith only [hl]

omit h in
theorem small_factor {a f g : ι → ℝ} (hv : Grade W 1 c f) (ha : Rapid R a)
    (hg : ∀ᶠ i in R.l, |g i| ≤ a i*f i) : Grade W 1 true g := by
  have hh := (Grade.quick (W:=W) (c:=true) (e:=0) (by rw [normalized_zero]; exact ha)).mul hv
  rw [zero_add,Bool.true_or] at hh
  exact grade_mono hh (hg.mono fun _ h ↦ h.trans (le_abs_self _))

variable (hw : T.get (fun i ↦ (Q i).H) =ᶠ[R.l] W.val)
include hw

omit h in
theorem H_value : Grade W 1 false (T.get fun i ↦ (Q i).H) := by
  apply Grade.basic
  refine (Poly.const R 1).congr ?_
  filter_upwards [hw,W.pos] with i hi hp
  simp [normalized,hi,hp.ne']

theorem side_grade : Grade W 1 false (fun i ↦ (Q i).side (T.atPt i)) := by
  apply grade_factor (H_value hw) (Poly.const R (exp 1))
  filter_upwards [h.active] with i hi
  rw [abs_of_pos ((Q i).side_pos _)]
  exact (Q i).side_H hi

theorem env_grade (hc : ∀ᶠ i in R.l, P.coreSet (T.atPt i)) :
    Grade W 1 false (fun i ↦ (Q i).env (T.atPt i)) := by
  apply grade_factor (H_value hw) (Poly.const R (exp 1))
  filter_upwards [h.active,hc] with i hi hh
  rw [abs_of_pos ((Q i).env_pos _)]
  exact (Q i).env_H hi hh

theorem env_small (hc : ∀ᶠ i in R.l, P.coreSet (T.atPt i))
    (he : ∀ᶠ i in R.l, P.r/2 ≤ ‖(T.atPt i).2-P.p‖) :
    Grade W 1 true (fun i ↦ (Q i).env (T.atPt i)) := by
  apply small_factor (h.side_grade hw)
    (h.cost_decay (hc.mono fun _ hi ↦ Region.core_m hi) 1 zero_lt_one)
  filter_upwards [h.active,hc,he] with i hi hh ha
  rw [abs_of_pos ((Q i).env_pos _)]
  exact (Q i).transition hi ha hh

theorem side_small (he : ∀ᶠ i in R.l, ‖(T.atPt i).2-P.p‖ ≤ P.r/100) :
    Grade W 1 true (fun i ↦ (Q i).side (T.atPt i)) := by
  have hc : ∀ᶠ i in R.l, P.coreSet (T.atPt i) := he.mono fun i hi ↦
    show ‖(T.atPt i).2-P.p‖ ≤ P.r by linarith [P.radius]
  apply small_factor (h.env_grade hw hc)
    (h.cost_decay (hc.mono fun _ hi ↦ Region.core_m hi) (1/2) (by norm_num))
  filter_upwards [h.active,he] with i hi hh
  rw [abs_of_pos ((Q i).side_pos _)]
  exact (Q i).center hi hh

end Test

end Packet

end RobustWave
