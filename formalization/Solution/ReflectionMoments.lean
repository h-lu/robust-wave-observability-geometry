module

public import Solution.ReflectionBlock

/-! A countable set of negative dilations with every polynomial moment equal to one and every absolute polynomial moment finite. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Reflect

open Metric Real TopologicalSpace
open scoped Matrix
variable {k n : ℕ}


def remaining (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive:=fun _ ↦ ℕ → ℝ) (fun _ ↦ 1)
    (fun p f k ↦ f k - (adjust p (f p)).choose.moment k) n

def row (n : ℕ) : Block n := (adjust n (remaining n n)).choose

theorem update (n k : ℕ) :
    remaining (n+1) k = remaining n k - (row n).moment k := rfl

theorem gone (hk : k < n) : remaining n k = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [update]
    by_cases he : k = n
    · rw [he,show (row n).moment n = remaining n n from
        (adjust n _).choose_spec.1,sub_self]
    have hl : k < n := by omega
    rw [ih hl,show (row n).moment k = 0 from ((adjust n _).choose_spec.2 k hl).1,sub_zero]

theorem partial_sum (n k : ℕ) :
    ∑ i ∈ Finset.range n, (row i).moment k = 1 - remaining n k := by
  induction n with
  | zero => simp [remaining]
  | succ n ih => rw [Finset.sum_range_succ,ih,update]; ring

abbrev Idx := Σ n, Fin (n+1)
def slope (p : Idx) := (row p.1).s p.2
def weight (k : ℕ) (p : Idx) := (row p.1).a p.2 * slope p ^ k

theorem slope_neg (p : Idx) : slope p ≤ -1 := (row _).neg _
theorem slope_abs (p : Idx) : 1 ≤ |slope p| := (row _).size _
theorem next (k : ℕ) (p : Idx) : weight (k+1) p = weight k p * slope p := by
  simp [weight,pow_succ,mul_assoc]

theorem absolute (k : ℕ) : Summable fun p ↦ |weight k p| := by
  refine (summable_sigma_of_nonneg (fun p ↦ abs_nonneg (weight k p))).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable,?_⟩
  simp_rw [tsum_fintype]
  change Summable (fun n ↦ (row n).norm k)
  apply Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg ((row n).norm_nonneg k)]
  exact ((adjust n _).choose_spec.2 k hn).2

theorem summable_weight (k : ℕ) : Summable (weight k) :=
  summable_abs_iff.mp (absolute k)

theorem moment (k : ℕ) : ∑' p, weight k p = 1 := by
  rw [(summable_weight k).tsum_sigma]
  simp_rw [tsum_fintype]
  have hs := (summable_weight k).sigma
  simp_rw [tsum_fintype] at hs
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  change (1:ℝ) = ∑ i ∈ Finset.range n, (row i).moment k
  rw [partial_sum,gone hn,sub_zero]

def budget (k : ℕ) := ∑' p, |weight k p|
theorem budget_nonneg (k : ℕ) : 0 ≤ budget k := tsum_nonneg (fun _ ↦ abs_nonneg _)

end Reflect

end RobustWave
