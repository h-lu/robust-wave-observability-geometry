module

public import Solution.DirectionTuple

/-! Diagonal choice of order with simultaneous bounds for the carrier derivatives and their symbols. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
namespace RobustWave

namespace Rays.Waves

open Layer Real Metric
open scoped NNReal
local notation "Sm" => ContDiff ℝ ∞
local notation "SmAt" => ContDiffAt ℝ ∞
variable {d : ℕ} {x y z u v : Site d} {s t l k r : ℝ} {a b f g h V : Site d → ℝ}
variable {P : Operator d} {m n : ℕ} {q : ℝ}

namespace Tube
variable (T : Tube d) {ξ : Vec d} {Y : Env d} {A C : Profile d} {p : Knobs} {y₀ : Site d}
open Packet (word word_nil word_cons word_reg)
variable {η : ℝ} {J : Circle d} {F G : State d} {w : List (Site d)}


def Budget (m : ℕ) (K : ℝ) : Prop :=
  ∀ n ≤ m, ∀ X : Args d n, ‖X‖ ≤ m →
    |T.sample (T.whole m) n X| ≤ K ∧ |T.sample (T.rem m) n X| ≤ K ∧
      ‖fderiv ℝ (T.sample (T.whole m) n) X‖ ≤ K

theorem eventual_budget (m : ℕ) : ∀ᶠ K in atTop, T.Budget m K := by
  unfold Budget
  apply (eventually_all_finite (finite_Iic m)).2
  intro n _
  have hc := isCompact_closedBall (0 : Args d n) m
  have hf := T.sample_reg (T.whole_reg m) n
  have hg := T.sample_reg (T.rem_reg m) n
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn
    (hf.fderiv_right (m:=∞) (by simp)).continuous.continuousOn
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop c]
    with K hak hbk hck X hX
  have hx : X ∈ closedBall (0 : Args d n) m := by rwa [mem_closedBall,dist_zero_right]
  exact ⟨(ha X hx).trans hak,(hb X hx).trans hbk,(hc' X hx).trans hck⟩

open scoped Classical in
def order (K : ℝ) := Nat.findGreatest (fun m ↦ T.Budget m K) ⌊K⌋₊

theorem order_large : Tendsto T.order atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro m
  filter_upwards [T.eventual_budget m,eventually_ge_atTop (m:ℝ)] with K hk hm
  classical
  exact Nat.le_findGreatest (P:=fun j ↦ T.Budget j K) (Nat.le_floor hm) hk

theorem order_valid : ∀ᶠ K in atTop, T.Budget (T.order K) K := by
  filter_upwards [T.eventual_budget 0] with K hk
  classical
  exact Nat.findGreatest_spec (P:=fun j ↦ T.Budget j K) (Nat.zero_le _) hk

variable {T} {K : ℝ}

theorem Budget.lip (hb : T.Budget m K) (hn : n ≤ m) {X X' : Args d n}
    (hx : ‖X‖ ≤ m) (hx' : ‖X'‖ ≤ m) :
    |T.sample (T.whole m) n X - T.sample (T.whole m) n X'| ≤ K * ‖X-X'‖ := by
  apply (convex_closedBall (0 : Args d n) m).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun x _ ↦ (T.sample_reg (T.whole_reg m) n).differentiable (by simp) x)
  · intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    exact (hb _ hn _ hx).2.2
  · rwa [mem_closedBall,dist_zero_right]
  · rwa [mem_closedBall,dist_zero_right]

end Tube

end Rays.Waves

end RobustWave
