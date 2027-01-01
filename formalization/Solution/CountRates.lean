module

public import Solution.MovingSums

/-! Counts along an arbitrary test, including the full coefficient set needed on a neighborhood. -/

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

theorem depth_poly : Poly R (fun i ↦ (depth P (T.atPt i):ℝ)) := by
  apply (((Poly.const R 4).mul h.m).add (Poly.const R 1)).mono
  filter_upwards [h.active] with i hi
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  have hp := zero_lt_one.trans (Region.m_gt hi.2)
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*P.m (T.atPt i))).le.trans (le_abs_self _)

theorem card : Poly R (fun i ↦ (((Q i).localSet (T.atPt i)).card:ℝ)) := by
  have hm := h.depth_poly
  apply (hm.mul (((Poly.const R (30*P.M)).mul ((h.μ.mul hm).pow 4)).pow
    (Module.finrank ℝ (Flat d)))).mono
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact ((Q i).rack_size (depth P (T.atPt i))).trans (le_abs_self _)

theorem keys_card : Poly R (fun i ↦ (((Q i).keys (T.atPt i)).card:ℝ)) := by
  apply (h.card.mul (Poly.const R (Finset.univ (α:=ColumnIndex d)).card)).congr
  exact Eventually.of_forall fun _ ↦ by simp [Batch.keys]

theorem pool (hv : Grade W 1 c (fun i ↦ (Q i).side (T.atPt i))) :
    Jets T 1 c (fun i ↦ (Q i).pool) := by
  apply (moving_jets h.card (F:=fun i S ↦ S.cover (Q i))
    (fun i S ↦ S.cover_reg _) (h.cover hv)).congr
  exact h.active.mono fun i hi ↦ ((Q i).pool_expansion hi.2).symm

end Test

end Packet

end RobustWave
