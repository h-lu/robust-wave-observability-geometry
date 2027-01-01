module

public import Solution.ChannelRates

/-! Thickened bands contain the short segments used in the mean value estimate. Conversion from scalar components costs only a dimension factor. -/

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

open StarFront

def zone (P : Region d) (J : ℝ) (x : Flat d) :=
  P.Active x ∧ J ≤ 2*P.m x ∧ P.m x ≤ 4*J

theorem band_in (hx : P.band J x) : zone P J x := by
  exact ⟨hx.1,by linarith [hx.2.2.1,Region.m_gt hx.1.2],by linarith [hx.2.2.2,hx.2.1]⟩

theorem segment_zone {K : ℝ} (hx : P.band J x) (hy : P.band J y)
    (hk : J/P.τ ≤ K) (he : dist x y ≤ 1/K) :
    segment ℝ x y ⊆ {z | zone P J z} := by
  have h₁ : 1/K ≤ P.τ/J := by
    simpa [one_div] using one_div_le_one_div_of_le (div_pos hx.pos P.short_pos) hk
  have ha : segment ℝ x y ⊆ closedBall x (1/K) :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self (dist_nonneg.trans he))
      (mem_closedBall.mpr ((dist_comm _ _).le.trans he))
  have hc : Convex ℝ {z : Flat d | |z.1| ≤ P.b+P.a} := by
    intro a ha b hb u v hu hv hh
    change |u*a.1+v*b.1| ≤ P.b+P.a
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)).trans_eq
      (by rw [←add_mul,hh,one_mul])
  intro z hz
  have ht : dist z x ≤ 2*(P.τ/J) := by linarith [mem_closedBall.mp (ha hz),dist_nonneg (x:=z) (y:=x)]
  have hh := hx.comparable ht
  exact ⟨⟨hc.segment_subset hx.1.1 hy.1.1 hz,hh.1⟩,hh.2⟩

theorem component_bound {L : ℝ} {p : Flat d} (hl : 0 ≤ L)
    (hp : ∀ i, |component p i| ≤ L) : ‖p‖ ≤ (d+1:ℝ)*L := by
  rw [Prod.norm_def]
  refine max_le ?_ ((vec_bound _).trans ?_)
  · rw [Real.norm_eq_abs]
    exact (hp none).trans (le_mul_of_one_le_left hl (by simp))
  · apply (Finset.sum_le_card_nsmul _ _ L (fun i _ ↦ ?_)).trans
    · simp only [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
      gcongr; linarith
    · rw [Real.norm_eq_abs]
      exact hp (some i)

theorem row_bound {L : ℝ} {p : Row d} (hl : 0 ≤ L)
    (hp : ∀ i, |readRow p i| ≤ L) : ‖p‖ ≤ (d+1:ℝ)*L := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  exact max_le ((hp none).trans (le_mul_of_one_le_left hl (by simp)))
    (component_bound hl (fun i ↦ hp (some i)))

theorem row_sub (p q : Row d) (i : Option (Coord d)) :
    readRow (p-q) i = readRow p i - readRow q i := by rcases i with _|(_|k) <;> rfl

theorem chan_bound {L : ℝ} {w : Reading d} (hl : 0 ≤ L)
    (h : ∀ k, |readChan w k| ≤ L) :
    ‖w.row‖ ≤ (d+1:ℝ)*L ∧ ‖w.q‖ ≤ (d+1:ℝ)*L :=
  ⟨row_bound hl (fun i ↦ h (false,i)),component_bound hl (fun i ↦ h (true,some i))⟩

theorem chan_sub {L : ℝ} {w v : Reading d} (hl : 0 ≤ L)
    (h : ∀ k, |readChan w k-readChan v k| ≤ L) :
    ‖w.row-v.row‖ ≤ (d+1:ℝ)*L ∧ |w.Q-v.Q| ≤ (d+1:ℝ)*L ∧ ‖w.q-v.q‖ ≤ (d+1:ℝ)*L := by
  refine ⟨row_bound hl (fun i ↦ ?_), (h (true,none)).trans (le_mul_of_one_le_left hl (by simp)),
    component_bound hl (fun i ↦ ?_)⟩
  · rw [row_sub]; exact h (false,i)
  · rcases i with _|i
    · exact h (true,some none)
    · exact h (true,some (some i))

end Packet

end RobustWave
