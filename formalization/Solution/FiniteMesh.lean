module

public import Solution.CoreStability
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Finite separated covers at arbitrary mesh. Real Haar volumes give the exact dimension powers for both the spacetime net and the translation packing. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Select
open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {r s a b M R L : ℝ} {A : Finset E}

def Spaced (r : ℝ) (A : Finset E) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < dist x y

def Mesh (S : Set E) (r : ℝ) (A : Finset E) : Prop :=
  ↑A ⊆ S ∧ Spaced r A ∧ ∀ x ∈ S, ∃ y ∈ A, dist x y ≤ r

theorem packing (hA : Spaced r A) (hS : (↑A : Set E) ⊆ closedBall 0 M)
    (hr : 0 < r) (hM : r ≤ M) : (A.card:ℝ) ≤ (3*M/r)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hd : (A : Set E).PairwiseDisjoint (fun x ↦ closedBall x (r/2)) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ := mem_closedBall.mp hz
    have h₂ := mem_closedBall.mp hz'
    linarith [hA x hx y hy hxy,dist_triangle x z y,dist_comm z x]
  have hs : (⋃ x ∈ A, closedBall x (r/2)) ⊆ closedBall (0:E) (3*M/2) := by
    refine iUnion₂_subset fun x hx ↦ closedBall_subset_closedBall' ?_
    linarith [mem_closedBall.mp (hS hx)]
  have ht := measureReal_mono (μ := μ) hs measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ ↦ measurableSet_closedBall)
    (fun _ _ ↦ measure_closedBall_lt_top.ne)] at ht
  have hM₀ := hr.trans_le hM
  have hpos : 0 < μ.real (ball (0:E) 1) := ENNReal.toReal_pos
    (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  simp only [μ.addHaar_real_closedBall _ (by positivity : 0 ≤ r/2),
    μ.addHaar_real_closedBall _ (by positivity : 0 ≤ 3*M/2),
    Finset.sum_const,nsmul_eq_mul,← mul_assoc] at ht
  refine ((le_div_iff₀ (pow_pos (half_pos hr) (finrank ℝ E))).mpr
    (le_of_mul_le_mul_right ht hpos)).trans ?_
  rw [← div_pow]
  exact le_of_eq (by congr 1; field_simp)

theorem mesh (hS : S ⊆ closedBall 0 M) (hr : 0 < r) (hM : r ≤ M) :
    ∃ A : Finset E, Mesh S r A ∧ (A.card:ℝ) ≤ (3*M/r)^finrank ℝ E := by
  classical
  let J := {n : ℕ | ∃ A : Finset E, (A : Set E) ⊆ S ∧ Spaced r A ∧ A.card = n}
  have hne : J.Nonempty := ⟨0,∅,by simp,by simp [Spaced],rfl⟩
  have hb : BddAbove J := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((3*M/r)^finrank ℝ E)
    refine ⟨n,?_⟩
    rintro _ ⟨a,ha,hd,rfl⟩
    exact_mod_cast (packing hd (ha.trans hS) hr hM).trans hn.le
  obtain ⟨A,ha,hd,he⟩ := Nat.sSup_mem hne hb
  refine ⟨A,⟨ha,hd,?_⟩,packing hd (ha.trans hS) hr hM⟩
  intro x hx
  by_contra! ht
  have hx' : x ∉ A := fun h ↦ (ht _ h).not_ge (by simpa using hr.le)
  have hJ : (insert x A).card ∈ J := by
    refine ⟨_,by simpa using (insert_subset hx ha),?_,rfl⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl|hu₁ <;> rcases Finset.mem_insert.mp hv with rfl|hv₁
    · exact (huv rfl).elim
    · exact ht _ hv₁
    · rw [dist_comm]; exact ht _ hu₁
    · exact hd _ hu₁ _ hv₁ huv
  have hh := le_csSup hb hJ
  rw [Finset.card_insert_of_notMem hx',he] at hh
  omega

theorem lower_card (ha : Mesh (closedBall (0:E) M) r A) (hr : 0 < r) (hm : 0 ≤ M) :
    M^finrank ℝ E ≤ (A.card:ℝ) * r^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hs : closedBall (0:E) M ⊆ ⋃ x ∈ A, closedBall x r := by
    intro y hy
    obtain ⟨x,hx,he⟩ := ha.2.2 y hy
    exact mem_iUnion₂.mpr ⟨x,hx,mem_closedBall.mpr he⟩
  have ht := (measureReal_mono (μ := μ) hs ((A.isCompact_biUnion (f := fun x ↦ closedBall x r) (fun _ _ ↦ isCompact_closedBall ..)).measure_lt_top.ne)).trans
    (measureReal_biUnion_finset_le _ _)
  have hpos : 0 < μ.real (ball (0:E) 1) := ENNReal.toReal_pos
    (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  simp only [μ.addHaar_real_closedBall _ hr.le,μ.addHaar_real_closedBall _ hm,
    Finset.sum_const,nsmul_eq_mul,← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht hpos

end Select

end RobustWave
