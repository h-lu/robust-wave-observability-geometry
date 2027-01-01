module

public import Solution.RawRates

/-! All derivatives of the columns cost at most powers after normalization. Their residuals gain arbitrary powers, including at both temporal cutoffs. -/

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
variable {j : ι → ColumnIndex d}
  (hv : Grade W 1 c (fun i ↦ (Q i).side (T.atPt i)))

omit h in
theorem central (ht : ∀ᶠ i in R.l, (S i).tube (Q i) (T.atPt i))
    (hv : Grade W 1 c (fun i ↦ (Q i).side (T.atPt i))) :
    Grade W 1 c (fun i ↦ (Q i).side (S i).c) := by
  apply grade_factor hv (Poly.const R (exp 1))
  filter_upwards [ht] with i hi
  rw [abs_of_pos ((Q i).side_pos _)]
  exact hi.compare

theorem cover (hv : Grade W 1 c (fun i ↦ (Q i).side (T.atPt i))) (S : ι → Station P) :
    Jets T 1 c (fun i ↦ (S i).cover (Q i)) := by
  rcases h.thin.split (fun i ↦ (S i).tube (Q i) (T.atPt i)) with ht|ht
  · exact cover_jets T (h.width_poly ht) (central ht hv)
  · apply (Jets.zero T 1 c).congr
    exact ht.mono fun _ hi ↦ (Station.cover_off hi).symm

theorem local_column (ha : ∀ᶠ i in R.l, (S i).onRay (Q i) (j i).1 (T.atPt i))
    (hc : Grade W 1 c (fun i ↦ (Q i).side (S i).c)) :
    Jets T 1 c (fun i ↦ (S i).column (Q i) (j i)) := by
  have hs : Jets T 1 c (fun i _ ↦ (Q i).side (S i).c) := bound_constant T hc
  have hw := clock_jets T (h.band_poly (ha.mono fun _ hi ↦ hi.tube))
  simpa only [add_zero,Bool.or_false] using! hs.mul (hw.mul (h.raw ha))

include hv
theorem column (S : ι → Station P) (j : ι → ColumnIndex d) :
    Jets T 1 c (fun i ↦ (S i).column (Q i) (j i)) := by
  rcases h.thin.split (fun i ↦ (S i).onRay (Q i) (j i).1 (T.atPt i)) with ha|ha
  · exact h.local_column ha (central (ha.mono fun _ hi ↦ hi.tube) hv)
  · apply (Jets.zero T 1 c).congr
    exact ha.mono fun i hi ↦ (Station.column_out (i:=j i) hi).symm

theorem residual {Ω : Set (Vec d)} (hΩ : SmoothDomain Ω)
    (S : ι → Station P) (j : ι → ColumnIndex d) :
    Jets T 1 true (fun i ↦ kg Ω (Q i).N ((S i).column (Q i) (j i))) := by
  rcases h.thin.split (fun i ↦ (S i).onRay (Q i) (j i).1 (T.atPt i)) with ha|ha
  · have ht := ha.mono fun _ hi ↦ hi.tube
    rcases h.thin.split (fun i ↦ |(S i).dt (T.atPt i)| < (S i).span/2) with he|he
    · have hs : Jets T 1 false (fun i _ ↦ (Q i).side (S i).c) :=
        bound_constant T (central ht hv.forget)
      apply (hs.mul (h.raw_error ha Ω)).congr
      filter_upwards [he] with i hi
      apply EventuallyEq.symm
      apply (kg_congr Ω _ (Station.time_column hi (Q i) (j i))).trans
      exact EventuallyEq.of_eq (kg_scale Ω _ _ (Station.raw_reg ..))
    · apply kg_jets hΩ h.mass
      apply h.local_column ha
      have hg := (Grade.quick (W:=W) (e:=0) (c:=true)
        (by rw [normalized_zero]; exact h.fringe ht)).mul hv
      rw [zero_add,Bool.true_or] at hg
      apply grade_mono hg
      filter_upwards [ht,he] with i hi hi'
      rw [abs_of_pos ((Q i).side_pos _)]
      exact (hi.fringe (le_of_not_gt hi')).trans (le_abs_self _)
  · apply (Jets.zero T 1 true).congr
    filter_upwards [ha] with i hi
    apply EventuallyEq.symm
    apply (kg_congr Ω _ (Station.column_out (i:=j i) hi)).trans
    exact EventuallyEq.of_eq (kg_zero ..)

end Test

end Packet

end RobustWave
