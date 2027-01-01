module

public import Solution.StationMesh

/-! A finite set of stations suffices on a neighborhood of every point of positive height. Its size admits a uniform polynomial bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Packet
open Metric Real Layer Lorentz.Repair Select
local notation "Sm" => ContDiff ℝ ∞
variable {d : ℕ} {P : StarFront.Region d} {x y z : Flat d} {J : ℝ}

open StarFront Module
namespace Batch
variable (Q : Batch P)

open scoped Classical
def rack (n : ℕ) := (Finset.range n).biUnion Q.row
def depth (P : Region d) (z : Flat d) := ⌈4*P.m z⌉₊
def localSet (z : Flat d) := Q.rack (depth P z)

theorem rack_le {n k : ℕ} (hle : n ≤ k) : Q.rack n ⊆ Q.rack k := by
  intro S hS
  obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hS
  exact Finset.mem_biUnion.mpr ⟨i,Finset.range_mono hle hi,hu⟩

theorem rack_size (n : ℕ) :
    ((Q.rack n).card:ℝ) ≤ n * Q.gridCost n := by
  have hh : (Q.rack n).card ≤ ∑ j ∈ Finset.range n, (Q.row j).card := Finset.card_biUnion_le
  apply (Nat.cast_le.mpr hh).trans
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_card_nsmul _ _ (Q.gridCost n) _)
  · simp
  · intro j hj
    apply (Q.row_card j).trans
    have hm : 0 ≤ P.M := zero_le_one.trans P.large
    have ha := Q.μpos
    have he : (j:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    unfold gridCost width scale; gcongr

theorem depth_ge (P : Region d) (z : Flat d) (hz : 0 < P.h z) :
    2*P.m z < depth P z := by
  apply lt_of_lt_of_le _ (Nat.le_ceil _)
  linarith [Region.m_gt hz]

theorem include_row {S : Station P} {j n : ℕ} (hy : 2*P.m y ≤ n)
    (ht : S.tube Q y) (hS : S ∈ Q.row j) : S ∈ Q.rack n := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_range.mpr ?_,hS⟩
  have hle := ht.bounds.2.1.trans hy
  rw [Q.row_index hS] at hle
  exact_mod_cast (by linarith : (j:ℝ) < n)

theorem include_local {S : Station P} {j : ℕ} (ht : S.tube Q z) (hS : S ∈ Q.row j) :
    S ∈ Q.localSet z := Q.include_row (depth_ge P z ht.bounds.1).le ht hS

theorem local_hit (hz : P.Active z) (he : P.r/100 ≤ ‖z.2-P.p‖) :
    ∃ S ∈ Q.localSet z, S.near Q z := by
  obtain ⟨j,S,hS,hn⟩ := Q.hit hz he
  exact ⟨S,Q.include_local hn.tube hS,hn⟩

theorem rack_sum {F : Station P → Flat d → ℝ} (hf : ∀ S z, ¬S.tube Q z → F S z = 0)
    {n k : ℕ} (hn : 2*P.m y ≤ n) (hk : 2*P.m y ≤ k) :
    (∑ S ∈ Q.rack n, F S y) = ∑ S ∈ Q.rack k, F S y := by
  have he {u v : ℕ} (hu : 2*P.m y ≤ u) (hle : u ≤ v) :
      (∑ S ∈ Q.rack u, F S y) = ∑ S ∈ Q.rack v, F S y := by
    apply Finset.sum_subset (Q.rack_le hle)
    intro S hS hn
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hS
    exact hf S y fun ht ↦ hn (Q.include_row hu ht hj)
  exact (le_total n k).elim (he hn) (fun h ↦ (he hk h).symm)

theorem depth_nhds (hz : 0 < P.h z) :
    ∀ᶠ y in 𝓝 z, 0 < P.h y ∧ 2*P.m y ≤ depth P z := by
  have hc : ContinuousAt P.m z :=
    continuousAt_const.add (continuousAt_const.div P.cont.continuousAt hz.ne')
  have ht : ContinuousAt (fun y ↦ 2*P.m y) z := continuousAt_const.mul hc
  exact (continuousAt_const.eventually_lt P.cont.continuousAt hz).and
    ((ht.eventually_lt continuousAt_const (depth_ge P z hz)).mono fun _ h ↦ h.le)

theorem local_sum {F : Station P → Flat d → ℝ} (hf : ∀ S z, ¬S.tube Q z → F S z = 0)
    (hz : 0 < P.h z) :
    (fun y ↦ ∑ S ∈ Q.localSet y, F S y) =ᶠ[𝓝 z] ∑ S ∈ Q.localSet z, F S := by
  filter_upwards [depth_nhds hz] with y hy
  rw [Finset.sum_apply]
  exact Q.rack_sum hf (depth_ge P y hy.1).le hy.2

end Batch

end Packet

end RobustWave
